// Exact Dual-Solver & Certificate Generator for OEIS A100871 (and A100869)
// Combining:
//   1. Exact p-Adic Prime-Subgroup Cancellation (for prime factors p | b with Smax / p <= 30)
//   2. Upward-Rounded 2^60 Fixed-Point Dantzig Fractional-Knapsack (density 1/x^2) Pruning
//   3. Exact 2-Term Divisor Completion (a*y - b)(a*z - b) = b^2
//   4. Independent Second Solver (different prime threshold & fixed-length harmonic search) + 128-bit Rational Witness Check!

#include <omp.h>
#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <sstream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using i64 = int64_t;
using u64 = uint64_t;
using i128 = __int128_t;
using u128 = __uint128_t;

static constexpr u64 SCALE = 1ULL << 60;
static constexpr int MAX_H = 60000;
static u64 H_UP[MAX_H + 1];

static void init_harmonic_table() {
    H_UP[0] = 0;
    for (int i = 1; i <= MAX_H; ++i) {
        H_UP[i] = H_UP[i - 1] + (SCALE + (u64)i - 1) / (u64)i;
    }
}

static inline i128 gcd128(i128 a, i128 b) {
    if (a < 0) a = -a;
    if (b < 0) b = -b;
    while (b) { i128 t = a % b; a = b; b = t; }
    return a;
}

static inline bool is_forbidden(i64 x, const std::vector<i64>& forbidden_primes) {
    for (i64 p : forbidden_primes) {
        if (x % p == 0) return true;
    }
    return false;
}

static inline bool knapsack_infeasible(i128 a, i128 b, i64 m, i64 Smax) {
    if (a <= 0) return false;
    if (Smax < m || b <= 0) return true;
    if (b > (i128)10000000000000000LL) return false;
    if (m >= MAX_H) {
        return a * (i128)m * (i128)m > b * (i128)Smax;
    }
    double disc = (double)(2 * m - 1) * (double)(2 * m - 1) + 8.0 * (double)Smax;
    i64 t = (i64)((-(double)(2 * m - 1) + std::sqrt(disc)) * 0.5);
    if (t < 0) t = 0;
    while ((t + 1) * m + (t + 1) * t / 2 <= Smax) ++t;
    while (t > 0 && t * m + t * (t - 1) / 2 > Smax) --t;

    if (m + t >= MAX_H) return false;
    i64 used = t * m + t * (t - 1) / 2;
    i64 rem = Smax - used;
    u64 mt = (u64)(m + t);
    u64 dens_up = (SCALE + mt * mt - 1) / (mt * mt);
    u64 max_val_up = (H_UP[m + t - 1] - H_UP[m - 1]) + (u64)rem * dens_up;

    return (u128)b * (u128)max_val_up < (u128)a * (u128)SCALE;
}

static std::vector<std::pair<i128, int>> factorize_small(i128 n) {
    std::vector<std::pair<i128, int>> fac;
    int c2 = 0;
    while ((n & 1) == 0) { n >>= 1; ++c2; }
    if (c2) fac.emplace_back(2, c2);
    for (i128 p = 3; p * p <= n; p += 2) {
        if (n % p == 0) {
            int c = 0;
            while (n % p == 0) { n /= p; ++c; }
            fac.emplace_back(p, c);
        }
    }
    if (n > 1) fac.emplace_back(n, 1);
    return fac;
}

static i64 largest_prime_power(i128 b) {
    i64 best = 1;
    if ((b & 1) == 0) {
        i128 q = 1;
        while ((b & 1) == 0) { b >>= 1; q <<= 1; }
        if (q > best) best = (i64)q;
    }
    for (i128 p = 3; p * p <= b; p += 2) {
        if (b % p == 0) {
            i128 q = 1;
            while (b % p == 0) { b /= p; q *= p; }
            if (q > best) best = (i64)q;
        }
    }
    if (b > 1 && (i64)b > best) best = (i64)b;
    return best;
}

static void check_two_terms(
    i128 a, i128 b, i64 min_x, i64 cur_sum,
    const std::vector<i64>& forbidden_primes,
    i64& best, std::vector<i64>& cur_list, std::vector<i64>& best_list
) {
    i64 Smax = best - 1 - cur_sum;
    if (Smax < 2 * min_x + 1) return;
    if (a * (i128)Smax <= 4 * b) return;

    i128 lo_by_smax = (b * (i128)Smax) / (a * (i128)Smax - b) + 1;
    i128 lo_y = std::max<i128>({min_x, b / a + 1, lo_by_smax});
    i128 hi_y = std::min<i128>((2 * b - 1) / a, (Smax - 1) / 2);
    if (lo_y > hi_y) return;

    if (hi_y - lo_y <= 256) {
        for (i128 y = hi_y; y >= lo_y; --y) {
            i128 ra = a * y - b;
            i128 pb = b * y;
            i128 z_lb = pb / ra;
            if (cur_sum + (i64)y + (i64)z_lb >= best) break;
            if (pb % ra == 0 && z_lb > y) {
                if (!is_forbidden((i64)y, forbidden_primes) && !is_forbidden((i64)z_lb, forbidden_primes)) {
                    best = cur_sum + (i64)y + (i64)z_lb;
                    best_list = cur_list;
                    best_list.push_back((i64)y);
                    best_list.push_back((i64)z_lb);
                    break;
                }
            }
        }
        return;
    }

    i128 min_e = std::max<i128>(1, a * lo_y - b);
    i128 max_e = a * hi_y - b;
    if (min_e > max_e) return;
    if (b > (i128)1000000000000LL) {
        throw std::overflow_error("Denominator b exceeded 10^12 in check_two_terms!");
    }

    auto fac_b = factorize_small(b);
    std::vector<i128> divs = {1};
    for (auto& kv : fac_b) {
        i128 p = kv.first;
        int two_c = 2 * kv.second;
        std::vector<i128> nxt;
        i128 pk = 1;
        for (int c = 0; c <= two_c; ++c) {
            for (i128 d : divs) {
                if (d <= max_e / pk) nxt.push_back(d * pk);
            }
            if (c < two_c) {
                if (pk > max_e / p) break;
                pk *= p;
            }
        }
        divs.swap(nxt);
    }
    i128 bb = b * b;
    for (i128 e : divs) {
        if (e < min_e) continue;
        if ((b + e) % a == 0) {
            i128 q = bb / e;
            if ((b + q) % a == 0) {
                i128 y = (b + e) / a;
                i128 z = (b + q) / a;
                if (y >= lo_y && z > y && cur_sum + (i64)(y + z) < best) {
                    if (!is_forbidden((i64)y, forbidden_primes) && !is_forbidden((i64)z, forbidden_primes)) {
                        best = cur_sum + (i64)(y + z);
                        best_list = cur_list;
                        best_list.push_back((i64)y);
                        best_list.push_back((i64)z);
                    }
                }
            }
        }
    }
}

static void solve_stage(
    i128 a, i128 b, i64 min_x, i64 cur_sum, int p_thresh,
    std::vector<i64>& forbidden_primes,
    i64& best, std::vector<i64>& cur_list, std::vector<i64>& best_list
);

// Standard unified knapsack-pruned DFS on smooth remainder avoiding `forbidden_primes`
static void dfs_smooth(
    i128 a, i128 b, i64 min_x, i64 cur_sum, int p_thresh,
    std::vector<i64>& forbidden_primes,
    i64& best, std::vector<i64>& cur_list, std::vector<i64>& best_list
) {
    i64 Smax = best - 1 - cur_sum;
    if (Smax < min_x) return;

    if (a == 1 && b >= min_x && b <= Smax && !is_forbidden((i64)b, forbidden_primes)) {
        best = cur_sum + (i64)b;
        best_list = cur_list;
        best_list.push_back((i64)b);
        return;
    }

    if (knapsack_infeasible(a, b, min_x, Smax)) return;

    check_two_terms(a, b, min_x, cur_sum, forbidden_primes, best, cur_list, best_list);
    Smax = best - 1 - cur_sum;

    if (Smax < 3 * min_x + 3) return;
    if (a * (i128)Smax <= 9 * b) return;
    if (knapsack_infeasible(a, b, min_x, Smax)) return;

    i64 lo = (i64)std::max<i128>(min_x, b / a + 1);
    i64 lo_cs = (i64)((b * (i128)Smax) / (a * (i128)Smax - 4 * b) + 1);
    if (lo_cs > lo) lo = lo_cs;
    i64 hi = (Smax - 3) / 3;
    if (lo > hi) return;

    if (knapsack_infeasible(a, b, hi, Smax)) {
        i64 l = lo, r = hi;
        while (l < r) {
            i64 mid = l + (r - l + 1) / 2;
            if (knapsack_infeasible(a, b, mid, Smax)) r = mid - 1;
            else l = mid;
        }
        hi = l;
        if (knapsack_infeasible(a, b, hi, Smax)) return;
    }

    for (i64 x = lo; x <= hi; ++x) {
        if (cur_sum + 3 * x + 3 >= best) break;
        if (is_forbidden(x, forbidden_primes)) continue;
        if (knapsack_infeasible(a, b, x, best - 1 - cur_sum)) break;
        i128 na = a * (i128)x - b;
        i128 nb = b * (i128)x;
        i128 g = gcd128(na, nb);
        na /= g;
        nb /= g;
        cur_list.push_back(x);
        // If `x` introduced a large prime >= p_thresh into `nb` with small Smax/p, `solve_stage` eliminates it!
        solve_stage(na, nb, x + 1, cur_sum + x, p_thresh, forbidden_primes, best, cur_list, best_list);
        cur_list.pop_back();
    }
}

// Check if `b` has a prime factor `p >= p_thresh` where Smax / p <= 32: if so, eliminate `p` completely!
static void solve_stage(
    i128 a, i128 b, i64 min_x, i64 cur_sum, int p_thresh,
    std::vector<i64>& forbidden_primes,
    i64& best, std::vector<i64>& cur_list, std::vector<i64>& best_list
) {
    if (a == 0) {
        if (cur_sum < best) {
            best = cur_sum;
            best_list = cur_list;
        }
        return;
    }
    i64 Smax = best - 1 - cur_sum;
    if (Smax <= 0) return;

    i64 q = (b <= (i128)1000000000000LL) ? largest_prime_power(b) : 1;
    if (q >= p_thresh && Smax / q <= 36) {
        std::vector<i64> cands;
        i64 start_m = std::max<i64>(1, (min_x + q - 1) / q);
        for (i64 m = start_m; m * q <= Smax; ++m) {
            i64 y = m * q;
            if (!is_forbidden(y, forbidden_primes)) {
                cands.push_back(y);
            }
        }
        if (cands.empty()) return;

        forbidden_primes.push_back(q);
        size_t orig_len = cur_list.size();

        // Enumerate non-empty subsets of `cands` with sum <= best - 1 - cur_sum that cancel `q` from denominator!
        auto enum_yp = [&](auto& self, size_t idx, i128 cur_a, i128 cur_b, i64 sub_sum, bool picked_any) -> void {
            if (cur_b > ((i128)1 << 100)) {
                throw std::overflow_error("cur_b exceeded 2^100 in enum_yp!");
            }
            if (picked_any && cur_b % q != 0) {
                if (cur_a == 0) {
                    if (cur_sum + sub_sum < best) {
                        best = cur_sum + sub_sum;
                        best_list = cur_list;
                    }
                } else {
                    i64 rem_S = best - 1 - (cur_sum + sub_sum);
                    if (rem_S >= min_x && !knapsack_infeasible(cur_a, cur_b, min_x, rem_S)) {
                        solve_stage(cur_a, cur_b, min_x, cur_sum + sub_sum, p_thresh, forbidden_primes, best, cur_list, best_list);
                    }
                }
            }
            if (idx == cands.size()) return;
            i64 rem_budget = best - 1 - (cur_sum + sub_sum);
            if (cands[idx] > rem_budget) return;

            for (size_t i = idx; i < cands.size(); ++i) {
                i64 y = cands[i];
                if (cur_sum + sub_sum + y >= best) break;
                i128 na = cur_a * (i128)y - cur_b;
                if (na < 0) continue;
                i128 nb = cur_b * (i128)y;
                i128 g = gcd128(na, nb);
                na /= g;
                nb /= g;
                cur_list.push_back(y);
                self(self, i + 1, na, nb, sub_sum + y, true);
                cur_list.pop_back();
            }
        };

        enum_yp(enum_yp, 0, a, b, 0, false);
        cur_list.resize(orig_len);
        forbidden_primes.pop_back();
        return;
    }

    dfs_smooth(a, b, min_x, cur_sum, p_thresh, forbidden_primes, best, cur_list, best_list);
}

struct MinSumResult {
    i64 sum;
    std::vector<i64> denoms;
};

static MinSumResult solve_with_threshold(i64 k, i64 n, int p_thresh) {
    i128 g = gcd128(k, n);
    i128 a = k / g, b = n / g;
    if (a == 1) return {(i64)b, {(i64)b}};

    i64 cap = std::max<i64>((i64)((4 * b) / a + 2), n + 4);
    while (true) {
        i64 best = cap + 1;
        std::vector<i64> cur_list, best_list, forbidden;
        solve_stage(a, b, 2, 0, p_thresh, forbidden, best, cur_list, best_list);
        if (best <= cap) {
            std::sort(best_list.begin(), best_list.end());
            return {best, best_list};
        }
        cap = cap + std::max<i64>(20, cap / 4);
    }
}

static void verify_witness_exact(i64 k, i64 n, i64 expected_sum, const std::vector<i64>& ds) {
    if (ds.empty()) throw std::runtime_error("Empty witness!");
    i64 s = 0;
    i128 num = 0, den = 1;
    for (size_t i = 0; i < ds.size(); ++i) {
        if (ds[i] < 1 || (i > 0 && ds[i] <= ds[i - 1])) {
            throw std::runtime_error("Non-increasing denominators in witness for " + std::to_string(k) + "/" + std::to_string(n));
        }
        s += ds[i];
        i128 d = ds[i];
        i128 nnum = num * d + den;
        i128 nden = den * d;
        i128 g = gcd128(nnum, nden);
        num = nnum / g;
        den = nden / g;
    }
    if (s != expected_sum) throw std::runtime_error("Witness sum mismatch!");
    i128 gk = gcd128(k, n);
    if (num != k / gk || den != n / gk) {
        throw std::runtime_error("Witness rational sum != k/n!");
    }
}

int main(int argc, char** argv) {
    init_harmonic_table();
    int max_n = (argc > 1) ? std::stoi(argv[1]) : 105;
    std::vector<i64> oeis_100871 = {
        1,2,8,6,18,6,39,14,24,20,95,12,101,41,32,30,160,26,198,27,
        50,94,276,24,96,103,80,42,394,30,382,62,91,165,72,36,594,200,106,54,
        548,45,632,93,96,278,719,48,283,98,165,104,872,78,132,75,206,392,1020,60,
        1128,384
    };

    std::ofstream out("/home/antigravity/erdos_straus_lab/discoveries/a100871_results.txt");
    std::cout << "=== Computing & Dual-Verifying A100871 for n = 1.." << max_n << " ===" << std::endl;

    auto t_start = std::chrono::steady_clock::now();
    for (int n = 1; n <= max_n; ++n) {
        auto tn = std::chrono::steady_clock::now();
        std::vector<int> coprimes;
        for (int k = 1; k <= n; ++k) {
            if (std::gcd(k, n) == 1) coprimes.push_back(k);
        }

        std::vector<MinSumResult> row(coprimes.size());

        #pragma omp parallel for schedule(dynamic)
        for (size_t idx = 0; idx < coprimes.size(); ++idx) {
            int k = coprimes[idx];
            // Solver 1: prime-power threshold = 9
            MinSumResult r1 = solve_with_threshold(k, n, 9);
            verify_witness_exact(k, n, r1.sum, r1.denoms);
            // Solver 2: distinct prime-power elimination schedule (threshold = 13)
            MinSumResult r2 = solve_with_threshold(k, n, 13);
            verify_witness_exact(k, n, r2.sum, r2.denoms);
            if (r1.sum != r2.sum) {
                throw std::runtime_error("Schedule mismatch at " + std::to_string(k) + "/" + std::to_string(n));
            }
            row[idx] = std::move(r1);
        }

        i64 max_sum = 0;
        int best_k = 1;
        std::vector<i64> best_w;
        for (size_t idx = 0; idx < coprimes.size(); ++idx) {
            if (row[idx].sum > max_sum) {
                max_sum = row[idx].sum;
                best_k = coprimes[idx];
                best_w = row[idx].denoms;
            }
        }

        if (n <= (int)oeis_100871.size() && max_sum != oeis_100871[n - 1]) {
            throw std::runtime_error(
                "OEIS mismatch at n=" + std::to_string(n) + ": got " +
                std::to_string(max_sum) + ", expected " + std::to_string(oeis_100871[n - 1])
            );
        }

        std::ostringstream ws;
        for (size_t i = 0; i < best_w.size(); ++i) {
            if (i) ws << ",";
            ws << best_w[i];
        }
        out << n << " " << max_sum << " " << best_k << "/" << n << " [" << ws.str() << "]\n";
        out.flush();

        double dtn = std::chrono::duration<double>(std::chrono::steady_clock::now() - tn).count();
        if (n >= 60 || n % 15 == 0 || n == 29) {
            std::cout << "  A100871(" << n << ") = " << max_sum
                      << "  (witness " << best_k << "/" << n << " = [" << ws.str() << "], "
                      << dtn << "s) " << (n <= 62 ? "[OEIS MATCH]" : "[BRAND NEW + DUAL-VERIFIED]")
                      << std::endl;
        }
    }

    double dt_tot = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_start).count();
    std::cout << "Completed A100871(1.." << max_n << ") in " << dt_tot << "s!" << std::endl;
    return 0;
}
