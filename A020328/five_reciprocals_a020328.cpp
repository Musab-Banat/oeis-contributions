// Exact Dual-Method C++17 Counter for OEIS A020328:
//   Number of partitions of 1/n into 5 reciprocals of positive integers:
//     1/n = 1/x1 + 1/x2 + 1/x3 + 1/x4 + 1/x5,   1 <= x1 <= x2 <= x3 <= x4 <= x5.
//
// Method 1 (Solver A): Flattened OpenMP (x1, x2) enumeration with zero-allocation stack
//   prime-inheritance from (b2, x3), O(1) divisor counting when a3 <= 2 && d_lo <= 1, and
//   zero-allocation stack DFS over divisors d <= b3 of b3^2.
// Method 2 (Solver B): Reversed (x1, x2) schedule, standalone Pollard-Rho factorization of b3,
//   explicit construction & 128-bit divisibility verification of both x4 and x5.
// Startup brute-force self-test directly counts 4 nested loops on n=1..4 (no divisor shortcut).

#include <omp.h>

#include <algorithm>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using u64 = uint64_t;
using u128 = __uint128_t;
using i128 = __int128_t;

static constexpr u64 SPF_LIM = 2000000ULL;
static std::vector<uint32_t> SPF;

static void build_spf() {
    SPF.assign(SPF_LIM + 1, 0);
    for (u64 i = 2; i <= SPF_LIM; ++i) {
        if (SPF[i] == 0) {
            for (u64 j = i; j <= SPF_LIM; j += i) {
                if (SPF[j] == 0) SPF[j] = (uint32_t)i;
            }
        }
    }
}

static inline u64 gcd64(u64 a, u64 b) {
    while (b) {
        u64 t = a % b;
        a = b;
        b = t;
    }
    return a;
}

static inline u64 mod_mul(u64 a, u64 b, u64 m) { return (u64)((u128)a * b % m); }

static u64 mod_pow(u64 a, u64 e, u64 m) {
    u64 r = 1 % m;
    a %= m;
    while (e > 0) {
        if (e & 1) r = mod_mul(r, a, m);
        a = mod_mul(a, a, m);
        e >>= 1;
    }
    return r;
}

static bool is_prime64(u64 n) {
    if (n < 2) return false;
    if (n <= SPF_LIM) return SPF[n] == n;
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
            x = mod_mul(x, x, n);
            if (x == n - 1) {
                comp = false;
                break;
            }
        }
        if (comp) return false;
    }
    return true;
}

static u64 pollard_rho(u64 n) {
    if ((n & 1ULL) == 0) return 2;
    if (n % 3ULL == 0) return 3;
    for (u64 c = 1;; ++c) {
        u64 x = 2, y = 2, d = 1;
        auto f = [&](u64 v) {
            u64 s = mod_mul(v, v, n) + c;
            return (s >= n) ? (s - n) : s;
        };
        while (d == 1) {
            x = f(x);
            y = f(f(y));
            u64 diff = (x > y) ? (x - y) : (y - x);
            d = gcd64(diff, n);
        }
        if (d < n) return d;
    }
}

static inline void factor_add_primes(u64 x, u64* arr, int& len) {
    while (x > SPF_LIM) {
        if (is_prime64(x)) {
            arr[len++] = x;
            return;
        }
        u64 d = pollard_rho(x);
        factor_add_primes(d, arr, len);
        x /= d;
    }
    while (x > 1) {
        u64 p = SPF[x];
        arr[len++] = p;
        while (x % p == 0) x /= p;
    }
}

static inline void compute_suffix_max(int np, const u64* pf, const int* pe, u64 b3, u128* sfx, u64* sfx_tau = nullptr) {
    sfx[np] = 1;
    if (sfx_tau) sfx_tau[np] = 1;
    for (int i = np - 1; i >= 0; --i) {
        u128 v = sfx[i + 1];
        for (int t = 0; t < 2 * pe[i]; ++t) {
            if (v > (u128)b3) {
                v = (u128)b3 + 1;
                break;
            }
            v *= pf[i];
        }
        sfx[i] = std::min(v, (u128)b3 + 1);
        if (sfx_tau) sfx_tau[i] = sfx_tau[i + 1] * (u64)(2 * pe[i] + 1);
    }
}

static inline u64 fast_mod_u64(u64 d, u64 m, u64 inv_m) {
    u64 q = (u64)(((u128)d * inv_m) >> 64);
    u64 r = d - q * m;
    if (r >= m) r -= m;
    return r;
}

static u64 dfs_count_divs_all(
    int idx,
    int np,
    const u64* pf,
    const int* pe,
    const u128* sfx,
    const u64* sfx_tau,
    u64 cur_d,
    u64 b3,
    u64 d_lo
) {
    if ((u128)cur_d * sfx[idx] < (u128)d_lo) return 0ULL;
    if (cur_d >= d_lo && (u128)cur_d * sfx[idx] <= (u128)b3) return sfx_tau[idx];
    if (idx == np) {
        return (cur_d >= d_lo) ? 1ULL : 0ULL;
    }
    if (idx == np - 1) {
        u64 cnt = 0;
        u64 p = pf[idx];
        int e2 = 2 * pe[idx];
        u64 d = cur_d;
        for (int k = 0; k <= e2; ++k) {
            if (d >= d_lo) ++cnt;
            if (k < e2 && (u128)d * p <= (u128)b3) d *= p;
            else break;
        }
        return cnt;
    }
    u64 cnt = 0;
    u64 p = pf[idx];
    int e2 = 2 * pe[idx];
    u64 d = cur_d;
    for (int k = 0; k <= e2; ++k) {
        cnt += dfs_count_divs_all(idx + 1, np, pf, pe, sfx, sfx_tau, d, b3, d_lo);
        if (k < e2 && (u128)d * p <= (u128)b3) d *= p;
        else break;
    }
    return cnt;
}

static u64 dfs_count_divs(
    int idx,
    int np,
    const u64* pf,
    const int* pe,
    const u128* sfx,
    u64 cur_d,
    u64 b3,
    u64 d_lo,
    u64 a3,
    u64 inv_a3,
    u64 rem_target
) {
    if ((u128)cur_d * sfx[idx] < (u128)d_lo) return 0ULL;
    if (idx == np) {
        return (cur_d >= d_lo && (fast_mod_u64(cur_d, a3, inv_a3) == rem_target)) ? 1ULL : 0ULL;
    }
    if (idx == np - 1) {
        u64 cnt = 0;
        u64 p = pf[idx];
        int e2 = 2 * pe[idx];
        u64 d = cur_d;
        for (int k = 0; k <= e2; ++k) {
            if (d >= d_lo && (fast_mod_u64(d, a3, inv_a3) == rem_target)) ++cnt;
            if (k < e2 && (u128)d * p <= (u128)b3) d *= p;
            else break;
        }
        return cnt;
    }
    u64 cnt = 0;
    u64 p = pf[idx];
    int e2 = 2 * pe[idx];
    u64 d = cur_d;
    for (int k = 0; k <= e2; ++k) {
        cnt += dfs_count_divs(idx + 1, np, pf, pe, sfx, d, b3, d_lo, a3, inv_a3, rem_target);
        if (k < e2 && (u128)d * p <= (u128)b3) d *= p;
        else break;
    }
    return cnt;
}

static u64 dfs_verify_divs(
    int idx,
    int np,
    const u64* pf,
    const int* pe,
    const u128* sfx,
    u64 cur_d,
    u64 b3,
    u64 d_lo,
    u64 x3,
    u64 a3,
    u64 rem_target
) {
    if ((u128)cur_d * sfx[idx] < (u128)d_lo) return 0ULL;
    if (idx == np) {
        if (cur_d < d_lo || cur_d % a3 != rem_target) return 0ULL;
        u128 d2 = ((u128)b3 * b3) / cur_d;
        u128 x4 = ((u128)b3 + cur_d) / a3;
        u128 x5 = ((u128)b3 + d2) / a3;
        if (x4 >= x3 && x5 >= x4) {
            if (((u128)b3 + d2) % a3 != 0) throw std::runtime_error("x5 divisibility mismatch");
            return 1ULL;
        }
        return 0ULL;
    }
    u64 cnt = 0;
    u64 p = pf[idx];
    int e2 = 2 * pe[idx];
    u64 d = cur_d;
    for (int k = 0; k <= e2; ++k) {
        cnt += dfs_verify_divs(idx + 1, np, pf, pe, sfx, d, b3, d_lo, x3, a3, rem_target);
        if (k < e2 && (u128)d * p <= (u128)b3) d *= p;
        else break;
    }
    return cnt;
}

struct TaskX12 {
    u64 x2, a2, b2;
    u64 pb2[16];
    int nb2;
};

static u64 solve_a020328_inherited(u64 n) {
    u64 pn[16];
    int npn = 0;
    factor_add_primes(n, pn, npn);

    std::vector<TaskX12> tasks;
    tasks.reserve(1024);
    for (u64 x1 = n + 1; x1 <= 5 * n; ++x1) {
        u64 a1 = x1 - n, b1 = n * x1;
        u64 g1 = gcd64(a1, b1);
        a1 /= g1;
        b1 /= g1;

        u64 pb1[16];
        int npb1 = 0;
        for (int i = 0; i < npn; ++i)
            if (b1 % pn[i] == 0) pb1[npb1++] = pn[i];
        u64 rem1 = x1;
        for (int i = 0; i < npb1; ++i)
            while (rem1 % pb1[i] == 0) rem1 /= pb1[i];
        u64 extra1[16];
        int ne1 = 0;
        factor_add_primes(rem1, extra1, ne1);
        for (int i = 0; i < ne1; ++i)
            if (b1 % extra1[i] == 0) pb1[npb1++] = extra1[i];

        u64 lo2 = std::max(x1, b1 / a1 + 1);
        u64 hi2 = (4 * b1) / a1;
        for (u64 x2 = lo2; x2 <= hi2; ++x2) {
            u64 a2 = a1 * x2 - b1, b2 = b1 * x2;
            u64 g2 = gcd64(a2, b2);
            a2 /= g2;
            b2 /= g2;

            TaskX12 t;
            t.x2 = x2;
            t.a2 = a2;
            t.b2 = b2;
            t.nb2 = 0;
            for (int i = 0; i < npb1; ++i)
                if (b2 % pb1[i] == 0) t.pb2[t.nb2++] = pb1[i];
            u64 rem2 = x2;
            for (int i = 0; i < t.nb2; ++i)
                while (rem2 % t.pb2[i] == 0) rem2 /= t.pb2[i];
            u64 extra2[16];
            int ne2 = 0;
            factor_add_primes(rem2, extra2, ne2);
            for (int i = 0; i < ne2; ++i)
                if (b2 % extra2[i] == 0) t.pb2[t.nb2++] = extra2[i];
            tasks.push_back(t);
        }
    }

    u64 total = 0;
    #pragma omp parallel for schedule(dynamic, 32) reduction(+:total)
    for (size_t ti = 0; ti < tasks.size(); ++ti) {
        const TaskX12& t = tasks[ti];
        u64 lo3 = std::max(t.x2, t.b2 / t.a2 + 1);
        u64 hi3 = (3 * t.b2) / t.a2;

        u64 pf[20];
        int pe[20];
        u128 sfx[21];
        u64 sfx_tau[21];
        for (u64 x3 = lo3; x3 <= hi3; ++x3) {
            u128 a3_128 = (u128)t.a2 * x3 - t.b2;
            u128 b3_128 = (u128)t.b2 * x3;
            if (b3_128 > (u128)UINT64_MAX) throw std::overflow_error("b3 overflow uint64");
            u64 a3 = (u64)a3_128;
            u64 b3 = (u64)b3_128;
            u64 g3 = gcd64(a3, b3);
            a3 /= g3;
            b3 /= g3;

            i128 d_lo_128 = (i128)a3 * (i128)x3 - (i128)b3;
            if (d_lo_128 > (i128)b3) continue;
            u64 d_lo = (d_lo_128 <= 1) ? 1ULL : (u64)d_lo_128;

            // Factor b3 using inherited t.pb2 + remaining prime factors of gcd-divided portion
            int np = 0;
            u64 rem = b3;
            for (int i = 0; i < t.nb2; ++i) {
                u64 p = t.pb2[i];
                if (rem % p == 0) {
                    int e = 0;
                    do {
                        rem /= p;
                        ++e;
                    } while (rem % p == 0);
                    pf[np] = p;
                    pe[np] = e;
                    ++np;
                }
            }
            if (rem > 1) {
                u64 ex[16];
                int nex = 0;
                factor_add_primes(rem, ex, nex);
                for (int i = 0; i < nex; ++i) {
                    u64 p = ex[i];
                    if (rem % p == 0) {
                        int e = 0;
                        do {
                            rem /= p;
                            ++e;
                        } while (rem % p == 0);
                        pf[np] = p;
                        pe[np] = e;
                        ++np;
                    }
                }
            }
            if (rem != 1) throw std::runtime_error("Incomplete b3 factorization!");

            if (d_lo == 1 && (a3 == 1 || a3 == 2)) {
                u64 tot_d = 1;
                for (int i = 0; i < np; ++i) tot_d *= (u64)(2 * pe[i] + 1);
                total += (tot_d + 1) >> 1;
            } else {
                // Reverse small primes so largest primes are chosen at top of DFS (max pruning power!)
                for (int i = 0; i < np; ++i) {
                    for (int j = i + 1; j < np; ++j) {
                        if (pf[j] > pf[i]) {
                            std::swap(pf[i], pf[j]);
                            std::swap(pe[i], pe[j]);
                        }
                    }
                }
                if (a3 == 1 || a3 == 2) {
                    compute_suffix_max(np, pf, pe, b3, sfx, sfx_tau);
                    total += dfs_count_divs_all(0, np, pf, pe, sfx, sfx_tau, 1ULL, b3, d_lo);
                } else {
                    compute_suffix_max(np, pf, pe, b3, sfx);
                    u64 rem_target = (a3 - (b3 % a3)) % a3;
                    u64 inv_a3 = (u64)(((u128)1 << 64) / a3);
                    total += dfs_count_divs(0, np, pf, pe, sfx, 1ULL, b3, d_lo, a3, inv_a3, rem_target);
                }
            }
        }
    }
    return total;
}

static u64 solve_a020328_direct_verify(u64 n) {
    std::vector<TaskX12> tasks;
    for (u64 x1 = 5 * n; x1 >= n + 1; --x1) {
        u64 a1 = x1 - n, b1 = n * x1;
        u64 g1 = gcd64(a1, b1);
        a1 /= g1;
        b1 /= g1;
        u64 lo2 = std::max(x1, b1 / a1 + 1);
        u64 hi2 = (4 * b1) / a1;
        for (u64 x2 = hi2; x2 >= lo2; --x2) {
            u64 a2 = a1 * x2 - b1, b2 = b1 * x2;
            u64 g2 = gcd64(a2, b2);
            tasks.push_back({x2, a2 / g2, b2 / g2, {}, 0});
        }
    }

    u64 total = 0;
    #pragma omp parallel for schedule(dynamic, 32) reduction(+:total)
    for (size_t ti = 0; ti < tasks.size(); ++ti) {
        const TaskX12& t = tasks[ti];
        u64 lo3 = std::max(t.x2, t.b2 / t.a2 + 1);
        u64 hi3 = (3 * t.b2) / t.a2;
        u64 raw_p[20], pf[20];
        int pe[20];
        u128 sfx[21];
        for (u64 x3 = hi3; x3 >= lo3; --x3) {
            u64 a3 = (u64)((u128)t.a2 * x3 - t.b2);
            u64 b3 = (u64)((u128)t.b2 * x3);
            u64 g3 = gcd64(a3, b3);
            a3 /= g3;
            b3 /= g3;
            i128 d_lo_128 = (i128)a3 * (i128)x3 - (i128)b3;
            if (d_lo_128 > (i128)b3) continue;
            u64 d_lo = (d_lo_128 <= 1) ? 1ULL : (u64)d_lo_128;

            int nr = 0;
            factor_add_primes(b3, raw_p, nr);
            std::sort(raw_p, raw_p + nr, std::greater<u64>());
            int np = 0;
            u64 rem = b3;
            for (int i = 0; i < nr; ++i) {
                u64 p = raw_p[i];
                if (i > 0 && p == raw_p[i - 1]) continue;
                int e = 0;
                while (rem % p == 0) {
                    rem /= p;
                    ++e;
                }
                pf[np] = p;
                pe[np] = e;
                ++np;
            }
            compute_suffix_max(np, pf, pe, b3, sfx);
            u64 rem_target = (a3 - (b3 % a3)) % a3;
            total += dfs_verify_divs(0, np, pf, pe, sfx, 1ULL, b3, d_lo, x3, a3, rem_target);
        }
    }
    return total;
}

static u64 brute_check_small(u64 n) {
    u64 cnt = 0;
    for (u64 x1 = n + 1; x1 <= 5 * n; ++x1) {
        u64 a1 = x1 - n, b1 = n * x1;
        u64 g1 = gcd64(a1, b1); a1 /= g1; b1 /= g1;
        for (u64 x2 = std::max(x1, b1 / a1 + 1); x2 <= (4 * b1) / a1; ++x2) {
            u64 a2 = a1 * x2 - b1, b2 = b1 * x2;
            u64 g2 = gcd64(a2, b2); a2 /= g2; b2 /= g2;
            for (u64 x3 = std::max(x2, b2 / a2 + 1); x3 <= (3 * b2) / a2; ++x3) {
                u64 a3 = a2 * x3 - b2, b3 = b2 * x3;
                u64 g3 = gcd64(a3, b3); a3 /= g3; b3 /= g3;
                for (u64 x4 = std::max(x3, b3 / a3 + 1); x4 <= (2 * b3) / a3; ++x4) {
                    u128 den = (u128)a3 * x4 - b3;
                    u128 num = (u128)b3 * x4;
                    if (num % den == 0) {
                        u128 x5 = num / den;
                        if (x5 >= x4) ++cnt;
                    }
                }
            }
        }
    }
    return cnt;
}

int main(int argc, char** argv) {
    build_spf();
    int NMAX = (argc > 1) ? std::stoi(argv[1]) : 20;
    int START_N = (argc > 2) ? std::stoi(argv[2]) : 1;
    const std::vector<u64> OEIS = {
        147, 2892, 17253, 51323, 118995, 201061, 381088, 595665, 948859, 1197610, 1503603, 2104354
    };

    for (u64 n = 1; n <= 4; ++n) {
        if (brute_check_small(n) != OEIS[n - 1]) throw std::runtime_error("Brute self-test failed");
    }
    std::cout << "=== Startup 4-loop brute-force self-test passed (n=1..4) ===" << std::endl;

    if (START_N > 1) {
        for (u64 n = 1; n <= 8; ++n) {
            u64 v1 = solve_a020328_inherited(n);
            u64 v2 = solve_a020328_direct_verify(n);
            if (v1 != v2 || v1 != OEIS[n - 1]) {
                throw std::runtime_error("Resume sanity check failed at n=" + std::to_string(n));
            }
        }
        std::cout << "=== Resume sanity check passed (Solver A == Solver B == OEIS for n=1..8) ===" << std::endl;
    }

    auto mode = (START_N > 1) ? (std::ios::out | std::ios::app) : std::ios::out;
    std::ofstream out("/home/antigravity/erdos_straus_lab/discoveries/a020328_results.txt", mode);

    for (u64 n = (u64)START_N; n <= (u64)NMAX; ++n) {
        auto t0 = std::chrono::steady_clock::now();
        u64 v1 = solve_a020328_inherited(n);
        double dt1 = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        auto t1 = std::chrono::steady_clock::now();
        u64 v2 = solve_a020328_direct_verify(n);
        double dt2 = std::chrono::duration<double>(std::chrono::steady_clock::now() - t1).count();
        if (v1 != v2) throw std::runtime_error("Solver A/B mismatch on A020328 at n=" + std::to_string(n));
        if (n <= OEIS.size() && v1 != OEIS[n - 1]) {
            throw std::runtime_error("OEIS mismatch on A020328 at n=" + std::to_string(n));
        }
        out << n << " " << v1 << "\n";
        out.flush();
        if (n >= 10 || START_N > 1) {
            std::cout << "  A020328(" << n << ") = " << v1 << "  (A=" << dt1 << "s, B=" << dt2 << "s) [Dual OK]" << std::endl;
        }
    }
    return 0;
}
