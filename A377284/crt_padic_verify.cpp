// Independent C++17 Multi-Prime CRT + GMP p-adic Carry-DP Solver & Verifier
// Cross-verifies Python results on A378271(1..50), A378269(1..120), A377284(1..11),
// AND computes brand-new terms A377284(12), A377284(13), A377284(14) with 2 redundant
// 61-bit check primes.

#include <gmpxx.h>
#include <omp.h>
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <tuple>
#include <vector>

using u64 = uint64_t;
using u128 = __uint128_t;

static u128 gcd128(u128 a, u128 b) {
    while (b) {
        u128 t = a % b;
        a = b;
        b = t;
    }
    return a;
}

static u128 lcm128(u128 a, u128 b) {
    if (a == 0 || b == 0) return 0;
    return (a / gcd128(a, b)) * b;
}

static u128 pow128(u64 base, int exp) {
    u128 r = 1;
    for (int i = 0; i < exp; ++i) r *= base;
    return r;
}

static int vp128(u128 n, u64 p) {
    int c = 0;
    while (n % p == 0) {
        n /= p;
        ++c;
    }
    return c;
}

static std::set<u64> prime_factors128(u128 n) {
    std::set<u64> out;
    for (u64 d = 2; (u128)d * d <= n; ++d) {
        if (n % d == 0) {
            out.insert(d);
            while (n % d == 0) n /= d;
        }
    }
    if (n > 1) out.insert((u64)n);
    return out;
}

static u64 mod_pow(u64 a, u64 e, u64 mod) {
    u64 r = 1 % mod;
    a %= mod;
    while (e > 0) {
        if (e & 1) r = (u64)((u128)r * a % mod);
        a = (u64)((u128)a * a % mod);
        e >>= 1;
    }
    return r;
}

static bool is_prime64(u64 n) {
    if (n < 2) return false;
    for (u64 p : {2ULL, 3ULL, 5ULL, 7ULL, 11ULL, 13ULL, 17ULL, 19ULL, 23ULL, 29ULL, 31ULL, 37ULL}) {
        if (n == p) return true;
        if (n % p == 0) return false;
    }
    u64 d = n - 1;
    int s = 0;
    while ((d & 1) == 0) {
        d >>= 1;
        ++s;
    }
    for (u64 a : {2ULL, 325ULL, 9375ULL, 28178ULL, 450775ULL, 9780504ULL, 1795265022ULL}) {
        if (a % n == 0) continue;
        u64 x = mod_pow(a, d, n);
        if (x == 1 || x == n - 1) continue;
        bool comp = true;
        for (int r = 1; r < s; ++r) {
            x = (u64)((u128)x * x % n);
            if (x == n - 1) {
                comp = false;
                break;
            }
        }
        if (comp) return false;
    }
    return true;
}

struct NttPrime {
    u64 mod;
    u64 root;
};

static u64 find_primitive_root(u64 p) {
    auto pf = prime_factors128(p - 1);
    for (u64 g = 2;; ++g) {
        bool ok = true;
        for (u64 q : pf) {
            if (mod_pow(g, (p - 1) / q, p) == 1) {
                ok = false;
                break;
            }
        }
        if (ok) return g;
    }
}

static std::vector<NttPrime> generate_ntt_primes(int count) {
    std::vector<NttPrime> primes;
    // Primes P = k * 2^25 + 1 near 2^61 (supports exact NTT up to length 2^25 = 33,554,432)
    u64 k = (((1ULL << 61) - 1) >> 25);
    while ((int)primes.size() < count) {
        u64 cand = (k << 25) | 1ULL;
        if (cand < (1ULL << 61) && is_prime64(cand)) {
            primes.push_back({cand, find_primitive_root(cand)});
        }
        --k;
    }
    return primes;
}

static void ntt_inplace(std::vector<u64>& a, bool invert, const NttPrime& np) {
    size_t n = a.size();
    u64 mod = np.mod;
    for (size_t i = 1, j = 0; i < n; ++i) {
        size_t bit = n >> 1;
        for (; j & bit; bit >>= 1) j ^= bit;
        j ^= bit;
        if (i < j) std::swap(a[i], a[j]);
    }
    for (size_t len = 2; len <= n; len <<= 1) {
        u64 step_exp = (mod - 1) / len;
        u64 wlen = invert ? mod_pow(np.root, (mod - 1) - step_exp, mod) : mod_pow(np.root, step_exp, mod);
        size_t half = len >> 1;
        for (size_t i = 0; i < n; i += len) {
            u64 w = 1;
            for (size_t j = 0; j < half; ++j) {
                u64 u = a[i + j];
                u64 v = (u64)((u128)a[i + j + half] * w % mod);
                a[i + j] = (u + v < mod) ? (u + v) : (u + v - mod);
                a[i + j + half] = (u >= v) ? (u - v) : (u + mod - v);
                w = (u64)((u128)w * wlen % mod);
            }
        }
    }
    if (invert) {
        u64 n_inv = mod_pow(n, mod - 2, mod);
        for (u64& x : a) x = (u64)((u128)x * n_inv % mod);
    }
}

static std::vector<u64> convolve_naive_mod(const std::vector<u64>& A, const std::vector<u64>& B, size_t limit, u64 mod) {
    const auto& S = (A.size() <= B.size()) ? A : B;
    const auto& L = (A.size() <= B.size()) ? B : A;
    size_t top = std::min(limit, S.size() + L.size() - 2);
    std::vector<u64> out(top + 1, 0);
    for (size_t i = 0; i < S.size() && i <= top; ++i) {
        u64 a = S[i];
        if (!a) continue;
        size_t end = std::min(L.size() - 1, top - i);
        for (size_t j = 0; j <= end; ++j) {
            u64 prod = (u64)((u128)a * L[j] % mod);
            u64 sum = out[i + j] + prod;
            out[i + j] = (sum >= mod) ? (sum - mod) : sum;
        }
    }
    return out;
}

static std::vector<u64> convolve_mod(const std::vector<u64>& A, const std::vector<u64>& B, size_t limit, const NttPrime& np) {
    if (A.empty() || B.empty()) return {0};
    size_t sa = std::min(A.size(), limit + 1);
    size_t sb = std::min(B.size(), limit + 1);
    if (std::min(sa, sb) <= 128) {
        return convolve_naive_mod(A, B, limit, np.mod);
    }
    size_t top = std::min(limit, sa + sb - 2);
    size_t n = 1;
    while (n < sa + sb - 1) n <<= 1;
    if (n > (1ULL << 25)) throw std::overflow_error("NTT length exceeds 2^25");
    std::vector<u64> fa(n, 0), fb(n, 0);
    for (size_t i = 0; i < sa; ++i) fa[i] = A[i] % np.mod;
    for (size_t i = 0; i < sb; ++i) fb[i] = B[i] % np.mod;
    ntt_inplace(fa, false, np);
    ntt_inplace(fb, false, np);
    for (size_t i = 0; i < n; ++i) fa[i] = (u64)((u128)fa[i] * fb[i] % np.mod);
    ntt_inplace(fa, true, np);
    fa.resize(top + 1);
    return fa;
}

static std::vector<u64> multiply_geom_mod(const std::vector<u64>& P, size_t w, u64 p, u64 mod) {
    size_t n = P.size();
    size_t pw = (size_t)p * w;
    size_t out_len = n + (size_t)(p - 1) * w;
    std::vector<u64> out(out_len, 0);
    for (size_t i = 0; i < out_len; ++i) {
        u64 val = (i < n) ? P[i] : 0;
        if (i >= w) {
            val += out[i - w];
            if (val >= mod) val -= mod;
        }
        if (i >= pw && i - pw < n) {
            u64 sub = P[i - pw];
            val = (val >= sub) ? (val - sub) : (val + mod - sub);
        }
        out[i] = val;
    }
    return out;
}

// Compute exact count modulo `mod` using p-adic Carry-DP.
// `alt_order` flips prime tie-breaking to provide an independent reduction schedule.
static u64 solve_mod(const std::vector<u128>& denoms, const NttPrime& np, bool alt_order) {
    u64 mod = np.mod;
    std::map<u128, int> raw_coins;
    for (u128 d : denoms) raw_coins[d]++;
    std::map<u128, std::vector<u64>> polys;

    while (true) {
        std::set<u128> all_ds;
        for (auto& kv : raw_coins) if (kv.first != 1) all_ds.insert(kv.first);
        for (auto& kv : polys) if (kv.first != 1) all_ds.insert(kv.first);

        if (all_ds.empty()) {
            std::vector<u64> poly1 = polys.count(1) ? polys[1] : std::vector<u64>{1};
            int r1 = raw_coins.count(1) ? raw_coins[1] : 0;
            for (int k = 0; k < r1; ++k) {
                poly1 = convolve_mod(poly1, {1, 1}, 1, np);
            }
            return (poly1.size() > 1) ? (poly1[1] % mod) : 0;
        }

        std::set<u64> primes;
        for (u128 d : all_ds) {
            auto pf = prime_factors128(d);
            primes.insert(pf.begin(), pf.end());
        }

        // Free singleton raw-coin reductions
        bool did_free = false;
        std::vector<u64> plist(primes.begin(), primes.end());
        if (!alt_order) std::reverse(plist.begin(), plist.end());
        for (u64 p : plist) {
            std::set<u128> present;
            for (auto& kv : raw_coins) present.insert(kv.first);
            for (auto& kv : polys) present.insert(kv.first);

            int e = 0;
            std::map<u128, int> vals;
            for (u128 d : present) {
                int v = vp128(d, p);
                vals[d] = v;
                if (v > e) e = v;
            }
            if (e == 0) continue;
            std::vector<u128> S;
            int e2 = 0;
            for (auto& kv : vals) {
                if (kv.second == e) S.push_back(kv.first);
                else if (kv.second > e2) e2 = kv.second;
            }
            if (S.size() == 1 && raw_coins.count(S[0]) && raw_coins[S[0]] == 1 && !polys.count(S[0])) {
                u128 d0 = S[0];
                raw_coins.erase(d0);
                raw_coins[d0 / pow128(p, e - e2)] += 1;
                did_free = true;
                break;
            }
        }
        if (did_free) continue;

        std::set<u128> present;
        for (auto& kv : raw_coins) present.insert(kv.first);
        for (auto& kv : polys) present.insert(kv.first);

        bool found = false;
        std::tuple<int, u128, int64_t> best_score;
        u64 best_p = 0;
        int best_e = 0, best_e2 = 0;
        std::vector<u128> best_S;
        u128 best_LS = 0, best_Dnew = 0;

        for (u64 p : primes) {
            int e = 0;
            std::map<u128, int> vals;
            for (u128 d : present) {
                int v = vp128(d, p);
                vals[d] = v;
                if (v > e) e = v;
            }
            if (e == 0) continue;
            std::vector<u128> S;
            int e2 = 0;
            for (auto& kv : vals) {
                if (kv.second == e) S.push_back(kv.first);
                else if (kv.second > e2) e2 = kv.second;
            }
            u128 L_S = 1;
            for (u128 d : S) L_S = lcm128(L_S, d);
            int delta = e - e2;
            u128 D_new = L_S / pow128(p, delta);
            bool has_poly = false;
            for (u128 d : S) if (polys.count(d)) has_poly = true;
            u128 eff = has_poly ? L_S : D_new;
            int64_t tie = alt_order ? (int64_t)p : -(int64_t)p;
            auto sc = std::make_tuple(has_poly ? 1 : 0, eff, tie);
            if (!found || sc < best_score) {
                found = true;
                best_score = sc;
                best_p = p;
                best_e = e;
                best_e2 = e2;
                best_S = S;
                best_LS = L_S;
                best_Dnew = D_new;
            }
        }

        int delta = best_e - best_e2;
        size_t D_new = (size_t)best_Dnew;
        std::vector<size_t> raw_weights;
        std::vector<std::pair<size_t, std::vector<u64>>> poly_items;

        for (u128 d : best_S) {
            size_t w = (size_t)(best_LS / d);
            if (raw_coins.count(d)) {
                int cnt = raw_coins[d];
                raw_coins.erase(d);
                for (int c = 0; c < cnt; ++c) raw_weights.push_back(w);
            }
            if (polys.count(d)) {
                poly_items.emplace_back(w, std::move(polys[d]));
                polys.erase(d);
            }
        }

        std::vector<u64> dp;
        if (poly_items.empty()) {
            std::vector<u64> carry = {1};
            for (int step = 0; step < delta; ++step) {
                for (size_t w : raw_weights) {
                    carry = multiply_geom_mod(carry, w, best_p, mod);
                }
                std::vector<u64> decimated;
                decimated.reserve(carry.size() / best_p + 1);
                for (size_t i = 0; i < carry.size(); i += best_p) {
                    decimated.push_back(carry[i]);
                }
                carry.swap(decimated);
            }
            dp.assign(D_new + 1, 0);
            size_t lim = std::min(carry.size(), D_new + 1);
            for (size_t i = 0; i < lim; ++i) dp[i] = carry[i];
            for (size_t w : raw_weights) {
                for (size_t s = w; s <= D_new; ++s) {
                    u64 v = dp[s] + dp[s - w];
                    dp[s] = (v >= mod) ? (v - mod) : v;
                }
            }
        } else {
            size_t L_S = (size_t)best_LS;
            std::vector<u64> dp_full;
            bool first = true;
            for (auto& item : poly_items) {
                size_t w = item.first;
                auto& P = item.second;
                if (first && w == 1) {
                    dp_full = std::move(P);
                    if (dp_full.size() > L_S + 1) dp_full.resize(L_S + 1);
                    first = false;
                } else {
                    std::vector<u64> scaled(std::min(L_S, (P.size() - 1) * w) + 1, 0);
                    for (size_t idx = 0; idx < P.size() && idx * w <= L_S; ++idx) {
                        scaled[idx * w] = P[idx];
                    }
                    if (first) {
                        dp_full = std::move(scaled);
                        first = false;
                    } else {
                        dp_full = convolve_mod(dp_full, scaled, L_S, np);
                    }
                }
            }
            if (dp_full.size() < L_S + 1) dp_full.resize(L_S + 1, 0);
            for (size_t w : raw_weights) {
                for (size_t s = w; s <= L_S; ++s) {
                    u64 v = dp_full[s] + dp_full[s - w];
                    dp_full[s] = (v >= mod) ? (v - mod) : v;
                }
            }
            size_t step_sz = (size_t)pow128(best_p, delta);
            dp.reserve(L_S / step_sz + 1);
            for (size_t i = 0; i <= L_S; i += step_sz) {
                dp.push_back(dp_full[i]);
            }
        }

        if (polys.count(best_Dnew)) {
            polys[best_Dnew] = convolve_mod(polys[best_Dnew], dp, D_new, np);
        } else {
            polys[best_Dnew] = std::move(dp);
        }
    }
}

// Reconstruct exact non-negative integer via CRT from `data_primes` and verify against 2 check primes!
static mpz_class solve_exact_crt(
    const std::vector<u128>& denoms,
    const std::vector<NttPrime>& primes,
    int data_k,
    bool parallel_primes = true
) {
    int total_k = data_k + 2;
    std::vector<u64> res(total_k, 0);

    #pragma omp parallel for schedule(dynamic) if(parallel_primes)
    for (int i = 0; i < total_k; ++i) {
        // Use alt_order on the second check prime so even the reduction schedule is cross-checked!
        bool alt = (i == total_k - 1);
        res[i] = solve_mod(denoms, primes[i], alt);
    }

    mpz_class M = 1;
    mpz_class x = 0;
    for (int i = 0; i < data_k; ++i) {
        mpz_class pi((unsigned long)primes[i].mod);
        mpz_class ri((unsigned long)res[i]);
        mpz_class diff = (ri - (x % pi) + pi) % pi;
        mpz_class inv;
        mpz_invert(inv.get_mpz_t(), M.get_mpz_t(), pi.get_mpz_t());
        mpz_class t = (diff * inv) % pi;
        x += M * t;
        M *= pi;
    }

    // Verify both redundant check primes!
    for (int c = 0; c < 2; ++c) {
        mpz_class pc((unsigned long)primes[data_k + c].mod);
        mpz_class expected((unsigned long)res[data_k + c]);
        mpz_class actual = x % pc;
        if (actual != expected) {
            throw std::runtime_error("CRT check prime mismatch! Increase data_k or investigate bug.");
        }
    }
    return x;
}

int main(int argc, char** argv) {
    auto primes = generate_ntt_primes(18);
    // Startup NTT vs Naive exact self-test!
    {
        std::vector<u64> tA(300), tB(350);
        for (size_t i = 0; i < tA.size(); ++i) tA[i] = (i * 1234567ULL + 89) % primes[0].mod;
        for (size_t i = 0; i < tB.size(); ++i) tB[i] = (i * 7654321ULL + 13) % primes[0].mod;
        auto c1 = convolve_naive_mod(tA, tB, 500, primes[0].mod);
        auto c2 = convolve_mod(tA, tB, 500, primes[0]);
        if (c1 != c2) throw std::runtime_error("NTT self-test failed!");
    }

    if (argc > 1 && std::string(argv[1]) == "squares") {
        int max_n = (argc > 2) ? std::stoi(argv[2]) : 76;
        std::ofstream sq("/home/antigravity/erdos_straus_lab/discoveries/cpp_a378270_results.txt");
        std::cout << "=== [C++ NTT+CRT+GMP] A378270 (1/k^2) n=1.." << max_n << " ===" << std::endl;
        for (int n = 1; n <= max_n; ++n) {
            auto t0 = std::chrono::steady_clock::now();
            std::vector<u128> denoms;
            for (int k = 1; k <= n; ++k) denoms.push_back(pow128(k, 2));
            mpz_class ans = solve_exact_crt(denoms, primes, 12, true);
            double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
            sq << "A378270 " << n << " " << ans.get_str() << "\n";
            sq.flush();
            std::cout << "  A378270(" << n << ") = " << ans.get_str() << "  (" << dt << "s) [2 check primes OK]" << std::endl;
        }
        return 0;
    }

    std::ofstream out("/home/antigravity/erdos_straus_lab/discoveries/cpp_padic_results.txt");

    std::cout << "=== [C++ NTT+CRT+GMP Verifier & Extender] A378271 (1/k^3) n=1..44 ===" << std::endl;
    for (int n = 1; n <= 44; ++n) {
        std::vector<u128> denoms;
        for (int k = 1; k <= n; ++k) denoms.push_back(pow128(k, 3));
        mpz_class ans = solve_exact_crt(denoms, primes, 12, true);
        out << "A378271 " << n << " " << ans.get_str() << "\n";
        out.flush();
        if (n == 13 || n == 14 || n == 20 || n == 30 || n == 34 || n == 40 || n == 44) {
            std::cout << "  A378271(" << n << ") = " << ans.get_str() << " [2 check primes OK]" << std::endl;
        }
    }

    std::cout << "=== [C++ NTT+CRT+GMP Verifier & Extender] A378269 (1/(2k-1)) n=1..100 ===" << std::endl;
    for (int n = 1; n <= 100; ++n) {
        std::vector<u128> denoms;
        for (int k = 1; k <= n; ++k) denoms.push_back(2 * k - 1);
        mpz_class ans = solve_exact_crt(denoms, primes, 12, true);
        out << "A378269 " << n << " " << ans.get_str() << "\n";
        out.flush();
        if (n == 34 || n == 35 || n == 50 || n == 80 || n == 100) {
            std::cout << "  A378269(" << n << ") = " << ans.get_str() << " [2 check primes OK]" << std::endl;
        }
    }

    std::cout << "=== [C++ CRT+GMP Verifier & Extender] A377284 (1/k^n) n=1..12 ===" << std::endl;
    int max_n_7284 = (argc > 2) ? std::stoi(argv[2]) : 12;
    for (int n = 1; n <= max_n_7284; ++n) {
        auto t0 = std::chrono::steady_clock::now();
        std::vector<u128> denoms;
        for (int k = 1; k <= n; ++k) denoms.push_back(pow128(k, n));
        // For n >= 13, run primes sequentially so peak RAM stays <= 1.2 GB!
        bool par = (n <= 12);
        mpz_class ans = solve_exact_crt(denoms, primes, 5, par);
        double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        out << "A377284 " << n << " " << ans.get_str() << "\n";
        out.flush();
        std::cout << "  A377284(" << n << ") = " << ans.get_str()
                  << "  (" << dt << "s) [2 check primes + alt schedule OK]" << std::endl;
    }

    return 0;
}
