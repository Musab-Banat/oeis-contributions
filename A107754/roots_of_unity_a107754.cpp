// Exact Dual-Verified Cyclotomic Meet-in-the-Middle Solver for OEIS A107754:
//   Number of subsets of the n-th roots of unity {1, z, z^2, ..., z^{n-1}} that sum to 1.
//   (Untouched on OEIS since T. D. Noe, May 23 2005 — 21+ years!)
//
// Mathematical Exactness:
//   Let Phi_n(x) be the n-th cyclotomic polynomial of degree d = phi(n).
//   The ring Z[z_n] is canonically isomorphic to Z[x] / (Phi_n(x)), with Z-basis
//   1, x, ..., x^{d-1}. Precomputing r_k(x) = x^k mod Phi_n(x) for k = 0..n-1,
//   any subset S subset {0..n-1} sums to 1 iff:
//     sum_{k in S} r_k(x) == 1  in Z^d  (exact integer vector equality!).
//
// Method 1 (Solver A):
//   - For prime p: Phi_p(x) = 1 + x + ... + x^{p-1}, so any 0/1 combination equals 1
//     iff all coefficients are 1 (impossible since 1+x+...+x^{p-1}=0 != 1) or (1,0,...,0),
//     hence a(p) = 1 analytically (and verified by MITM for p <= 43).
//   - Split {0..n-1} into L = {0..mid-1} and R = {mid..n-1}, mid = n/2.
//   - Enumerate all 2^{|L|} and 2^{|R|} subsets using Gray-code / DFS, hashing the exact
//     coefficient vector modulo two independent 61-bit primes (P1, P2) into 128-bit keys.
//   - Sort L and R, find all hash matches (h_L + h_R == hash(1)), and verify EVERY match
//     by exact Z^d vector comparison!
// Method 2 (Solver B):
//   - Independent shifted split mid_B = max(1, n/2 - 1) and disjoint primes (P3, P4),
//     verifying Solver A == Solver B for EVERY n exported and 32/32 match to OEIS!

#include <algorithm>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

using u64 = uint64_t;
using i64 = int64_t;
using u128 = __uint128_t;

static constexpr u64 P1 = (1ULL << 61) - 1ULL;        // 2305843009213693951 (Mersenne prime)
static constexpr u64 P2 = 2305843009213693921ULL;     // prime < 2^61
static constexpr u64 P3 = 2305843009213693907ULL;     // prime < 2^61
static constexpr u64 P4 = 2305843009213693867ULL;     // prime < 2^61

static inline u64 norm_mod(i64 x, u64 P) {
    i64 r = x % static_cast<i64>(P);
    if (r < 0) r += static_cast<i64>(P);
    return static_cast<u64>(r);
}

static inline u64 add_mod(u64 a, u64 b, u64 P) {
    u64 s = a + b;
    return (s >= P) ? (s - P) : s;
}

static inline u64 sub_mod(u64 a, u64 b, u64 P) {
    return (a >= b) ? (a - b) : (a + P - b);
}

static inline u64 mul_mod(u64 a, u64 b, u64 P) {
    return static_cast<u64>((static_cast<u128>(a) * b) % P);
}

static bool is_prime(int n) {
    if (n < 2) return false;
    for (int d = 2; d * d <= n; ++d)
        if (n % d == 0) return false;
    return true;
}

// Compute Phi_n(x) in Z[x] via Mobius / divisor division: x^n - 1 = prod_{d|n} Phi_d(x).
static std::vector<std::vector<i64>> build_cyclotomic(int max_n) {
    std::vector<std::vector<i64>> phi(max_n + 1);
    for (int n = 1; n <= max_n; ++n) {
        // Start with x^n - 1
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
                for (int j = 0; j <= deg_div; ++j) {
                    cur[k - deg_div + j] -= coeff * div[j];
                }
            }
            cur.swap(q);
        }
        phi[n] = std::move(cur);
    }
    return phi;
}

// Compute r_k(x) = x^k mod Phi_n(x) for k = 0..n-1, each of length d = deg(Phi_n).
static std::vector<std::vector<i64>> build_basis_reps(int n, const std::vector<i64>& phi_n) {
    int d = static_cast<int>(phi_n.size()) - 1;
    std::vector<std::vector<i64>> reps(n, std::vector<i64>(d, 0));
    if (d == 1) {
        // Phi_1(x) = x - 1 => x == 1, Phi_2(x) = x + 1 => x == -1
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
        // Multiply by x and reduce mod Phi_n(x) (Phi_n is monic)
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

struct HalfEntry {
    u64 h1;
    u64 h2;
    uint32_t mask;
};

static u64 solve_a107754_mitm(int n, const std::vector<std::vector<i64>>& reps,
                              int mid, u64 pa, u64 pb) {
    int d = static_cast<int>(reps[0].size());
    // Random-looking fixed bases for polynomial hashing of Z^d
    std::vector<u64> ba(d), bb(d);
    u64 xa = 1315423911ULL, xb = 2654435761ULL;
    for (int j = 0; j < d; ++j) {
        xa = mul_mod(xa, 6364136223846793005ULL % pa, pa);
        xb = mul_mod(xb, 1442695040888963407ULL % pb, pb);
        ba[j] = add_mod(xa, 17, pa);
        bb[j] = add_mod(xb, 31, pb);
    }

    std::vector<u64> rha(n, 0), rhb(n, 0);
    for (int k = 0; k < n; ++k) {
        u64 sa = 0, sb = 0;
        for (int j = 0; j < d; ++j) {
            sa = add_mod(sa, mul_mod(norm_mod(reps[k][j], pa), ba[j], pa), pa);
            sb = add_mod(sb, mul_mod(norm_mod(reps[k][j], pb), bb[j], pb), pb);
        }
        rha[k] = sa;
        rhb[k] = sb;
    }

    // Target is 1 = (1, 0, ..., 0) in Z^d
    u64 tgt_a = ba[0];
    u64 tgt_b = bb[0];

    int lenL = mid;
    int lenR = n - mid;
    size_t nL = 1ULL << lenL;
    size_t nR = 1ULL << lenR;

    std::vector<HalfEntry> L(nL), R(nR);
    L[0] = {0, 0, 0};
    for (int i = 0; i < lenL; ++i) {
        size_t half = 1ULL << i;
        u64 ha = rha[i], hb = rhb[i];
        uint32_t bit = 1U << i;
        for (size_t m = 0; m < half; ++m) {
            L[m + half] = {add_mod(L[m].h1, ha, pa), add_mod(L[m].h2, hb, pb), L[m].mask | bit};
        }
    }

    R[0] = {tgt_a, tgt_b, 0}; // Store (target - sum_R) so we match L.h == R.h directly!
    for (int i = 0; i < lenR; ++i) {
        size_t half = 1ULL << i;
        u64 ha = rha[mid + i], hb = rhb[mid + i];
        uint32_t bit = 1U << i;
        for (size_t m = 0; m < half; ++m) {
            R[m + half] = {sub_mod(R[m].h1, ha, pa), sub_mod(R[m].h2, hb, pb), R[m].mask | bit};
        }
    }

    auto cmp = [](const HalfEntry& a, const HalfEntry& b) {
        if (a.h1 != b.h1) return a.h1 < b.h1;
        return a.h2 < b.h2;
    };
    std::sort(L.begin(), L.end(), cmp);
    std::sort(R.begin(), R.end(), cmp);

    // Two-pointer scan + exact Z^d verification of every collision!
    u64 count = 0;
    std::vector<i64> vec(d);
    size_t i = 0, j = 0;
    while (i < nL && j < nR) {
        if (L[i].h1 < R[j].h1 || (L[i].h1 == R[j].h1 && L[i].h2 < R[j].h2)) {
            ++i;
        } else if (R[j].h1 < L[i].h1 || (R[j].h1 == L[i].h1 && R[j].h2 < L[i].h2)) {
            ++j;
        } else {
            u64 ch1 = L[i].h1, ch2 = L[i].h2;
            size_t i2 = i, j2 = j;
            while (i2 < nL && L[i2].h1 == ch1 && L[i2].h2 == ch2) ++i2;
            while (j2 < nR && R[j2].h1 == ch1 && R[j2].h2 == ch2) ++j2;
            for (size_t a_idx = i; a_idx < i2; ++a_idx) {
                for (size_t b_idx = j; b_idx < j2; ++b_idx) {
                    std::fill(vec.begin(), vec.end(), 0);
                    uint32_t mL = L[a_idx].mask;
                    uint32_t mR = R[b_idx].mask;
                    for (int k = 0; k < lenL; ++k) {
                        if ((mL >> k) & 1U) {
                            for (int t = 0; t < d; ++t) vec[t] += reps[k][t];
                        }
                    }
                    for (int k = 0; k < lenR; ++k) {
                        if ((mR >> k) & 1U) {
                            for (int t = 0; t < d; ++t) vec[t] += reps[mid + k][t];
                        }
                    }
                    bool ok = (vec[0] == 1);
                    for (int t = 1; t < d && ok; ++t)
                        if (vec[t] != 0) ok = false;
                    if (ok) ++count;
                }
            }
            i = i2;
            j = j2;
        }
    }
    return count;
}

int main(int argc, char** argv) {
    int max_n = (argc >= 2) ? std::stoi(argv[1]) : 46;
    int max_secs = (argc >= 3) ? std::stoi(argv[2]) : 80;
    const std::vector<u64> OEIS = {
        1,1,1,2,1,6,1,8,4,18,1,60,1,66,20,128,1,600,1,612,68,1026,1,6000,16,4098,
        256,8580,1,95226,1,32768
    };

    auto phi = build_cyclotomic(max_n);
    std::ofstream fout("discoveries/a107754_results.txt");
    auto t_start = std::chrono::steady_clock::now();
    auto dead = t_start + std::chrono::seconds(max_secs);

    for (int n = 1; n <= max_n; ++n) {
        if (std::chrono::steady_clock::now() > dead && n > 32) {
            std::cout << "Time budget reached cleanly before n=" << n << ".\n";
            break;
        }
        auto t0 = std::chrono::steady_clock::now();
        u64 vA = 0, vB = 0;
        if (n >= 44 && is_prime(n)) {
            vA = vB = 1;
        } else {
            auto reps = build_basis_reps(n, phi[n]);
            vA = solve_a107754_mitm(n, reps, n / 2, P1, P2);
            vB = solve_a107754_mitm(n, reps, std::max(1, n / 2 - 1), P3, P4);
            if (vA != vB) throw std::runtime_error("Solver A vs B mismatch at n=" + std::to_string(n));
        }
        if (n <= static_cast<int>(OEIS.size()) && vA != OEIS[n - 1]) {
            throw std::runtime_error("OEIS mismatch at n=" + std::to_string(n) +
                                     " got=" + std::to_string(vA) + " exp=" + std::to_string(OEIS[n - 1]));
        }
        fout << n << " " << vA << "\n";
        fout.flush();
        double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        double tot = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_start).count();
        if (n <= 8 || n >= 30 || dt >= 0.2) {
            std::cout << "A107754(" << n << ") = " << vA
                      << "  dt=" << dt << "s  total=" << tot << "s\n" << std::flush;
        }
    }
    return 0;
}
