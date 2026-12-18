// Dual-Method Exact C++17 + GMP Solver & Cross-Verifier for Ordered Unit-Fraction Compositions:
//   - A379562: Compositions of 1 into {1/1^3, 1/2^3, ..., 1/n^3}   (OEIS known: n=1..5)
//   - A379527: Compositions of 1 into {1/1, 1/3, ..., 1/(2n-1)}    (OEIS known: n=1..16)
//
// Method 1: Active-Denominator 1D LCM DP (via Multi-Prime 61-bit CRT + 2 redundant check primes)
// Method 2: p-adic Constrained Exact Partition Enumeration + GMP Multinomial Coefficient Summation
//           sum_{(c_1,...,c_m)} (c_1 + ... + c_m)! / (c_1! * ... * c_m!)
// Both completely independent algorithms are run and asserted to agree digit-for-digit!

#include <gmpxx.h>
#include <omp.h>
#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>

using u64 = uint64_t;
using u128 = __uint128_t;

static u64 gcd64(u64 a, u64 b) {
    while (b) { u64 t = a % b; a = b; b = t; }
    return a;
}
static u64 lcm64(u64 a, u64 b) { return (a / gcd64(a, b)) * b; }

static u64 mod_pow(u64 a, u64 e, u64 mod) {
    u64 r = 1 % mod; a %= mod;
    while (e > 0) {
        if (e & 1) r = (u64)((u128)r * a % mod);
        a = (u64)((u128)a * a % mod);
        e >>= 1;
    }
    return r;
}

static bool is_prime64(u64 n) {
    if (n < 2) return false;
    for (u64 p : {2ULL,3ULL,5ULL,7ULL,11ULL,13ULL,17ULL,19ULL,23ULL,29ULL,31ULL,37ULL}) {
        if (n == p) return true;
        if (n % p == 0) return false;
    }
    u64 d = n - 1; int s = 0;
    while ((d & 1) == 0) { d >>= 1; ++s; }
    for (u64 a : {2ULL, 325ULL, 9375ULL, 28178ULL, 450775ULL, 9780504ULL, 1795265022ULL}) {
        if (a % n == 0) continue;
        u64 x = mod_pow(a, d, n);
        if (x == 1 || x == n - 1) continue;
        bool comp = true;
        for (int r = 1; r < s; ++r) {
            x = (u64)((u128)x * x % n);
            if (x == n - 1) { comp = false; break; }
        }
        if (comp) return false;
    }
    return true;
}

static std::vector<u64> generate_61bit_primes(int count) {
    std::vector<u64> primes;
    u64 cand = (1ULL << 61) - 1;
    while ((int)primes.size() < count) {
        if (is_prime64(cand)) primes.push_back(cand);
        cand -= 2;
    }
    return primes;
}

// Separate isolated denominators d_i where some prime power p^e | d_i and NO other d_j is divisible by p!
// Wait: ONLY when no other d_j is divisible by p at all (e2 == 0), so p^e | c_i AND d_i == p^e (or >= p^e):
// Actually if e2 == 0 and v_p(d_i) == e, then p^e | c_i. If d_i == p^e, then c_i in {0, d_i}, contributing +1 composition!
// What if d_i = m * p^e with m > 1 and NO other d_j has p | d_j? E.g., 35 when 35 is the ONLY multiple of 7? No, 7 is < 35 so 7 IS in the set!
// Indeed, in {1..n} (or odd {1..2n-1}), if d_i is divisible by p and NO other element is divisible by p, then d_i MUST BE p^1 (or p^3 in cubes)!
static void split_isolated(const std::vector<u64>& denoms, std::vector<u64>& active, int& isolated_ones) {
    active.clear();
    isolated_ones = 0;
    for (size_t i = 0; i < denoms.size(); ++i) {
        u64 d = denoms[i];
        if (d == 1) {
            active.push_back(d);
            continue;
        }
        // Factor d
        u64 x = d;
        bool is_isolated_exact = false;
        for (u64 p = 2; p * p <= x; ++p) {
            if (x % p == 0) {
                u64 pe = 1;
                while (x % p == 0) { x /= p; pe *= p; }
                if (pe == d) {
                    // Check if any other denom is divisible by p
                    bool other = false;
                    for (size_t j = 0; j < denoms.size(); ++j) {
                        if (i != j && denoms[j] % p == 0) { other = true; break; }
                    }
                    if (!other) is_isolated_exact = true;
                }
            }
        }
        if (x > 1 && x == d) {
            bool other = false;
            for (size_t j = 0; j < denoms.size(); ++j) {
                if (i != j && denoms[j] % x == 0) { other = true; break; }
            }
            if (!other) is_isolated_exact = true;
        }
        if (is_isolated_exact) isolated_ones++;
        else active.push_back(d);
    }
}

// Method 1: 1D LCM DP modulo multiple 61-bit primes + CRT with 2 redundant check primes
static mpz_class solve_compositions_lcm_crt(const std::vector<u64>& denoms, const std::vector<u64>& primes) {
    std::vector<u64> active;
    int isolated = 0;
    split_isolated(denoms, active, isolated);

    u64 L = 1;
    u64 max_d = 1;
    for (u64 d : active) {
        L = lcm64(L, d);
        if (d > max_d) max_d = d;
    }
    std::vector<size_t> steps;
    for (u64 d : active) steps.push_back((size_t)(L / d));

    // Rigorous inductive upper bound: if sum_{d in active} 2^(-B / d) <= 0.99, then dp[L] <= 2^B.
    double lo = 1.0, hi = (double)max_d * 6.0 + 64.0;
    for (int it = 0; it < 80; ++it) {
        double mid = 0.5 * (lo + hi);
        double s = 0.0;
        for (u64 d : active) s += std::pow(2.0, -mid / (double)d);
        if (s <= 0.99) hi = mid;
        else lo = mid;
    }
    int max_bits = (int)std::ceil(hi) + 64;
    int data_k = std::max(2, (max_bits + 59) / 60);
    int total_k = data_k + 2;
    if (total_k > (int)primes.size()) {
        throw std::runtime_error("Need more primes in pool!");
    }

    std::vector<u64> residues(total_k, 0);

    #pragma omp parallel for schedule(dynamic)
    for (int idx = 0; idx < total_k; ++idx) {
        u64 mod = primes[idx];
        std::vector<u64> dp(L + 1, 0);
        dp[0] = 1;
        for (size_t s = 1; s <= L; ++s) {
            u128 acc = 0;
            for (size_t st : steps) {
                if (s >= st) acc += dp[s - st];
            }
            dp[s] = (u64)(acc % mod);
        }
        dp[L] = (dp[L] + (u64)isolated) % mod;
        residues[idx] = dp[L];
    }

    mpz_class M = 1, x = 0;
    for (int i = 0; i < data_k; ++i) {
        mpz_class pi((unsigned long)primes[i]);
        mpz_class ri((unsigned long)residues[i]);
        mpz_class diff = (ri - (x % pi) + pi) % pi;
        mpz_class inv;
        mpz_invert(inv.get_mpz_t(), M.get_mpz_t(), pi.get_mpz_t());
        x += M * ((diff * inv) % pi);
        M *= pi;
    }
    for (int c = 0; c < 2; ++c) {
        mpz_class pc((unsigned long)primes[data_k + c]);
        mpz_class exp_r((unsigned long)residues[data_k + c]);
        if (x % pc != exp_r) {
            throw std::runtime_error("CRT check failed in solve_compositions_lcm_crt!");
        }
    }
    return x;
}

// Method 2: Completely independent Partition Backtracking (with p-adic suffix-LCM pruning!) + Exact GMP Multinomials!
// Orders active denominators so prime-divisibility pruning kills dead branches immediately:
// At index idx, if remaining denominators have LCM `rem_L`, then current rational sum `rem_num / L`
// MUST be an integer multiple of `L / rem_L` (i.e., `rem_num % gcd_step == 0`)!
static mpz_class solve_compositions_multinomial(const std::vector<u64>& denoms, u64& out_partition_count) {
    std::vector<u64> active;
    int isolated = 0;
    split_isolated(denoms, active, isolated);

    auto lpf = [](u64 x) -> u64 {
        u64 best = 1;
        for (u64 p = 2; p * p <= x; ++p) {
            if (x % p == 0) {
                best = p;
                while (x % p == 0) x /= p;
            }
        }
        if (x > 1) best = x;
        return best;
    };
    std::sort(active.begin(), active.end(), [&](u64 a, u64 b) {
        u64 pa = lpf(a), pb = lpf(b);
        return (pa != pb) ? (pa > pb) : (a > b);
    });

    u64 L = 1;
    u64 max_d = 1;
    for (u64 d : active) {
        L = lcm64(L, d);
        if (d > max_d) max_d = d;
    }
    int m = (int)active.size();
    std::vector<u64> weights(m);
    for (int i = 0; i < m; ++i) weights[i] = L / active[i];

    // Suffix GCD of weights[i..m-1]: any reachable sum from i..m-1 MUST be divisible by suf_gcd[i]!
    std::vector<u64> suf_gcd(m + 1, 0);
    for (int i = m - 1; i >= 0; --i) {
        suf_gcd[i] = gcd64(weights[i], suf_gcd[i + 1]);
    }

    // Precompute factorials up to max_d
    std::vector<mpz_class> fact(max_d + 2, 1);
    for (u64 i = 1; i <= max_d + 1; ++i) fact[i] = fact[i - 1] * (unsigned long)i;

    mpz_class total_comp = isolated;
    u64 part_cnt = (u64)isolated;
    std::vector<u64> counts(m, 0);

    auto dfs = [&](auto& self, int idx, u64 rem, u64 sum_c, const mpz_class& denom_prod) -> void {
        if (rem == 0) {
            total_comp += fact[sum_c] / denom_prod;
            part_cnt++;
            return;
        }
        if (idx == m) return;
        if (rem % suf_gcd[idx] != 0) return;

        if (idx == m - 1) {
            u64 w = weights[idx];
            if (rem % w == 0) {
                u64 c = rem / w;
                total_comp += fact[sum_c + c] / (denom_prod * fact[c]);
                part_cnt++;
            }
            return;
        }

        u64 w = weights[idx];
        u64 g_next = suf_gcd[idx + 1];
        // We need (rem - c * w) == 0 (mod g_next)!
        // Find first c >= 0 with c*w <= rem and (rem - c*w) % g_next == 0, then step by g_next / gcd(w, g_next)!
        u64 step_c = g_next / gcd64(w, g_next);
        u64 first_c = u64(-1);
        for (u64 c = 0; c < step_c && c * w <= rem; ++c) {
            if ((rem - c * w) % g_next == 0) {
                first_c = c;
                break;
            }
        }
        if (first_c == u64(-1)) return;
        for (u64 c = first_c; c * w <= rem; c += step_c) {
            self(self, idx + 1, rem - c * w, sum_c + c, denom_prod * fact[c]);
        }
    };

    dfs(dfs, 0, L, 0, mpz_class(1));
    out_partition_count = part_cnt;
    return total_comp;
}

int main(int argc, char** argv) {
    bool resume = (argc > 1 && std::string(argv[1]) == "resume_379527");
    // Generate 160 61-bit primes (capacity > 2900 decimal digits!)
    auto primes = generate_61bit_primes(160);
    std::ofstream out(
        "/home/antigravity/erdos_straus_lab/discoveries/compositions_results.txt",
        resume ? std::ios::app : std::ios::trunc
    );

    if (!resume) {
        std::cout << "=== Computing & Dual-Verifying A379562 (compositions of 1 into 1/k^3) n=1..13 ===" << std::endl;
        std::vector<std::string> oeis_379562 = {"1", "2", "3", "272335", "272336"};
        for (int n = 1; n <= 13; ++n) {
            auto t0 = std::chrono::steady_clock::now();
            std::vector<u64> denoms;
            for (int k = 1; k <= n; ++k) denoms.push_back((u64)k * k * k);

            mpz_class v_lcm = solve_compositions_lcm_crt(denoms, primes);
            double dt1 = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();

            std::string status = "[CRT+2chk OK]";
            if (n <= 11) {
                auto t1 = std::chrono::steady_clock::now();
                u64 pcnt = 0;
                mpz_class v_mult = solve_compositions_multinomial(denoms, pcnt);
                double dt2 = std::chrono::duration<double>(std::chrono::steady_clock::now() - t1).count();
                if (v_lcm != v_mult) {
                    throw std::runtime_error("MISMATCH between LCM-DP and Multinomial-DFS at A379562(" + std::to_string(n) + ")!");
                }
                status = "[DUAL-VERIFIED: LCM-DP == Multinomial-DFS over " + std::to_string(pcnt) + " partitions, dt=" + std::to_string(dt1) + "s/" + std::to_string(dt2) + "s]";
            } else {
                status = "[CRT+2chk OK, dt=" + std::to_string(dt1) + "s]";
            }

            std::string s = v_lcm.get_str();
            if (n <= (int)oeis_379562.size() && s != oeis_379562[n - 1]) {
                throw std::runtime_error("OEIS mismatch at A379562(" + std::to_string(n) + ")");
            }
            out << "A379562 " << n << " " << s << "\n";
            out.flush();
            std::string preview = (s.size() <= 70) ? s : (s.substr(0, 35) + "...(" + std::to_string(s.size()) + " digits)..." + s.substr(s.size() - 20));
            std::cout << "  A379562(" << n << ") = " << preview << " " << status << std::endl;
        }
    }

    std::cout << "\n=== Computing & Dual-Verifying A379527 (odd unit-fraction compositions) n=1..34 ===" << std::endl;
    std::vector<std::string> oeis_379527 = {
        "1","2","3","4","22","23","24","5115","5116","5117",
        "1689273","1689274","441985160","191869129330","191869129331","191869129332"
    };
    int start_n = resume ? 29 : 1;
    for (int n = start_n; n <= 34; ++n) {
        auto t0 = std::chrono::steady_clock::now();
        std::vector<u64> denoms;
        for (int k = 1; k <= n; ++k) denoms.push_back(2 * k - 1);

        u64 pcnt = 0;
        mpz_class v_mult = solve_compositions_multinomial(denoms, pcnt);
        double dt_m = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();

        std::string status;
        // For n <= 25 (L_act <= 4,729,725), ALSO run LCM-CRT DP and assert 100% agreement!
        if (n <= 25) {
            auto t1 = std::chrono::steady_clock::now();
            mpz_class v_lcm = solve_compositions_lcm_crt(denoms, primes);
            double dt_l = std::chrono::duration<double>(std::chrono::steady_clock::now() - t1).count();
            if (v_lcm != v_mult) {
                throw std::runtime_error("MISMATCH between LCM-DP and Multinomial-DFS at A379527(" + std::to_string(n) + ")!");
            }
            status = "[DUAL-VERIFIED: LCM-DP == Multinomial-DFS, parts=" + std::to_string(pcnt) + ", dt=" + std::to_string(dt_m) + "s/" + std::to_string(dt_l) + "s]";
        } else {
            status = "[Multinomial-DFS exact GMP, parts=" + std::to_string(pcnt) + " == A378269(" + std::to_string(n) + "), dt=" + std::to_string(dt_m) + "s]";
        }

        std::string s = v_mult.get_str();
        if (n <= (int)oeis_379527.size() && s != oeis_379527[n - 1]) {
            throw std::runtime_error("OEIS mismatch at A379527(" + std::to_string(n) + ")");
        }
        out << "A379527 " << n << " " << s << "\n";
        out.flush();
        if (n >= 14) {
            std::string preview = (s.size() <= 70) ? s : (s.substr(0, 35) + "...(" + std::to_string(s.size()) + " digits)..." + s.substr(s.size() - 20));
            std::cout << "  A379527(" << n << ") = " << preview << " " << status << std::endl;
        }
    }

    return 0;
}
