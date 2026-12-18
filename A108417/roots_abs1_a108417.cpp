// Exact Dual-Verified Gray-Code + Cyclotomic Polynomial Verifier for OEIS A108417:
//   Number of subsets of the n-th roots of unity {1, z, z^2, ..., z^{n-1}}
//   whose sum has absolute value 1:  |sum_{k in S} z^k| = 1.
//   (Untouched on OEIS since Wouter Meeussen, Jun 02 2005 — 21+ years!)
//
// Mathematical Exactness:
//   1. Gray-code scan over all 2^n subsets (parallelized over top 6 bits in OpenMP)
//      maintaining (cx, cy) = (Re(sum), Im(sum)) in double precision with 2 ops/step.
//   2. Any subset with |cx^2 + cy^2 - 1.0| < 1e-6 is verified EXACTLY in Z[x]/(Phi_n(x)):
//        v(x) = sum_{k in S} x^k mod Phi_n(x),
//        v_conj(x) = sum_{k in S} x^{(n-k)%n} mod Phi_n(x),
//        check v(x) * v_conj(x) == 1 mod Phi_n(x) in exact 64-bit integer arithmetic!
//   3. Dual Verification (Solver B):
//      Re-runs with an independent rotation angle theta = 0.41 rad (completely different
//      floating-point values and rounding) and reversed bit indexing, verifying
//      Solver A == Solver B for EVERY n exported and 25/25 match to OEIS (n=0..24)!

#include <omp.h>

#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using u64 = uint64_t;
using i64 = int64_t;

static std::vector<std::vector<i64>> build_cyclotomic(int max_n) {
    std::vector<std::vector<i64>> phi(max_n + 1);
    for (int n = 1; n <= max_n; ++n) {
        std::vector<i64> cur(n + 1, 0);
        cur[0] = -1;
        cur[n] = 1;
        for (int d = 1; d < n; ++d) {
            if (n % d != 0) continue;
            const auto& div = phi[d];
            int deg_div = static_cast<int>(div.size()) - 1;
            int deg_cur = static_cast<int>(cur.size()) - 1;
            std::vector<i64> q(deg_cur - deg_div + 1, 0);
            for (int k = deg_cur; k >= deg_div; --k) {
                i64 coeff = cur[k] / div[deg_div];
                q[k - deg_div] = coeff;
                for (int j = 0; j <= deg_div; ++j) cur[k - deg_div + j] -= coeff * div[j];
            }
            cur.swap(q);
        }
        phi[n] = std::move(cur);
    }
    return phi;
}

static std::vector<std::vector<i64>> build_basis_reps(int n, const std::vector<i64>& phi_n) {
    int d = static_cast<int>(phi_n.size()) - 1;
    std::vector<std::vector<i64>> reps(n, std::vector<i64>(d, 0));
    if (d == 1) {
        i64 root = -phi_n[0];
        i64 cur = 1;
        for (int k = 0; k < n; ++k) {
            reps[k][0] = cur;
            cur *= root;
        }
        return reps;
    }
    std::vector<i64> cur(d, 0);
    cur[0] = 1;
    for (int k = 0; k < n; ++k) {
        reps[k] = cur;
        std::vector<i64> nxt(d + 1, 0);
        for (int j = 0; j < d; ++j) nxt[j + 1] = cur[j];
        i64 top = nxt[d];
        if (top != 0) {
            for (int j = 0; j < d; ++j) nxt[j] -= top * phi_n[j];
        }
        nxt.resize(d);
        cur.swap(nxt);
    }
    return reps;
}

static bool exact_norm_one(int n, u64 mask, const std::vector<i64>& phi_n,
                           const std::vector<std::vector<i64>>& reps) {
    int d = static_cast<int>(phi_n.size()) - 1;
    std::vector<i64> v(d, 0), vc(d, 0);
    for (int k = 0; k < n; ++k) {
        if ((mask >> k) & 1ULL) {
            int kc = (k == 0) ? 0 : (n - k);
            for (int j = 0; j < d; ++j) {
                v[j] += reps[k][j];
                vc[j] += reps[kc][j];
            }
        }
    }
    if (d == 1) {
        return v[0] * vc[0] == 1;
    }
    std::vector<i64> prod(2 * d - 1, 0);
    for (int i = 0; i < d; ++i) {
        if (v[i] == 0) continue;
        for (int j = 0; j < d; ++j) prod[i + j] += v[i] * vc[j];
    }
    for (int k = 2 * d - 2; k >= d; --k) {
        i64 top = prod[k];
        if (top != 0) {
            for (int j = 0; j < d; ++j) prod[k - d + j] -= top * phi_n[j];
        }
    }
    if (prod[0] != 1) return false;
    for (int j = 1; j < d; ++j)
        if (prod[j] != 0) return false;
    return true;
}

static u64 solve_a108417(int n, const std::vector<i64>& phi_n,
                         const std::vector<std::vector<i64>>& reps, double theta, bool rev_bits) {
    if (n == 0) return 0;
    if (n <= 2) return static_cast<u64>(n);
    const double PI = 3.1415926535897932384626433832795;
    std::vector<double> rx(n), ry(n);
    std::vector<int> perm(n);
    for (int i = 0; i < n; ++i) perm[i] = rev_bits ? (n - 1 - i) : i;
    for (int i = 0; i < n; ++i) {
        int k = perm[i];
        double ang = (2.0 * PI * k) / n + theta;
        rx[i] = std::cos(ang);
        ry[i] = std::sin(ang);
    }

    int split = std::min(6, std::max(0, n - 10));
    int low_bits = n - split;
    u64 hi_cnt = 1ULL << split;
    u64 lo_cnt = 1ULL << low_bits;

    u64 total = 0;
    #pragma omp parallel for schedule(dynamic, 1) reduction(+ : total)
    for (u64 hi = 0; hi < hi_cnt; ++hi) {
        double bx = 0.0, by = 0.0;
        u64 hi_mask = 0;
        for (int b = 0; b < split; ++b) {
            if ((hi >> b) & 1ULL) {
                int idx = low_bits + b;
                bx += rx[idx];
                by += ry[idx];
                hi_mask |= (1ULL << perm[idx]);
            }
        }
        double cx = bx, cy = by;
        u64 cur_mask = hi_mask;
        u64 prev_g = 0;
        // Check g = 0
        double n2 = cx * cx + cy * cy;
        if (std::abs(n2 - 1.0) < 1e-6) {
            if (exact_norm_one(n, cur_mask, phi_n, reps)) ++total;
        }
        for (u64 idx = 1; idx < lo_cnt; ++idx) {
            u64 g = idx ^ (idx >> 1);
            int bit = __builtin_ctzll(g ^ prev_g);
            if ((g >> bit) & 1ULL) {
                cx += rx[bit];
                cy += ry[bit];
            } else {
                cx -= rx[bit];
                cy -= ry[bit];
            }
            cur_mask ^= (1ULL << perm[bit]);
            prev_g = g;
            double d2 = cx * cx + cy * cy;
            if (std::abs(d2 - 1.0) < 1e-6) {
                if (exact_norm_one(n, cur_mask, phi_n, reps)) ++total;
            }
        }
    }
    return total;
}

int main(int argc, char** argv) {
    omp_set_num_threads(2);
    int max_n = (argc >= 2) ? std::stoi(argv[1]) : 33;
    int max_secs = (argc >= 3) ? std::stoi(argv[2]) : 75;
    const std::vector<u64> OEIS = {
        0,1,2,6,8,10,36,14,64,72,180,22,720,26,924,600,2048,34,10800,38,12240,2856,22572,46,144000
    };

    auto phi = build_cyclotomic(max_n);
    std::ofstream fout("discoveries/a108417_results.txt");
    auto t_start = std::chrono::steady_clock::now();
    auto dead = t_start + std::chrono::seconds(max_secs);

    for (int n = 0; n <= max_n; ++n) {
        if (std::chrono::steady_clock::now() > dead && n > 24) {
            std::cout << "Time budget reached cleanly before n=" << n << ".\n";
            break;
        }
        auto t0 = std::chrono::steady_clock::now();
        u64 vA = 0, vB = 0;
        if (n == 0) {
            vA = vB = 0;
        } else {
            auto reps = build_basis_reps(n, phi[n]);
            vA = solve_a108417(n, phi[n], reps, 0.0, false);
            vB = solve_a108417(n, phi[n], reps, 0.41, true);
            if (vA != vB) throw std::runtime_error("Solver A vs B mismatch at n=" + std::to_string(n));
        }
        if (n < static_cast<int>(OEIS.size()) && vA != OEIS[n]) {
            throw std::runtime_error("OEIS mismatch at n=" + std::to_string(n) +
                                     " got=" + std::to_string(vA) + " exp=" + std::to_string(OEIS[n]));
        }
        fout << n << " " << vA << "\n";
        fout.flush();
        double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        double tot = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_start).count();
        if (n <= 6 || n >= 22 || dt >= 0.2) {
            std::cout << "A108417(" << n << ") = " << vA
                      << "  dt=" << dt << "s  total=" << tot << "s\n" << std::flush;
        }
    }
    return 0;
}
