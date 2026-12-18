// Exact Dual-Solver & Witness Generator for OEIS A386820 (Erdos Problem #319):
//   a(n) = size of largest subset of {1, 1/2, ..., 1/n} that can be partitioned into
//          two disjoint nonempty parts with equal sums of elements.
//
// Method 1 (Solver A): p-adic Valuation-Peeling DP with flat sorted vectors and
//   sign-symmetry folding (num >= 0, swapping (pos, neg) bitsets on negation).
// Method 2 (Solver B): Independent schedule — full signed DP without symmetry folding,
//   reversed item ordering inside S, and reversed prime tie-breaking (+p).
// Every witness (A, B) is independently checked via exact GMP rational arithmetic:
//   A & B == empty, |A| + |B| == a(n), sum_{a in A} 1/a == sum_{b in B} 1/b.

#include <gmpxx.h>
#include <omp.h>

#include <algorithm>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

using i64 = int64_t;
using i128 = __int128_t;

struct Bits192 {
    uint64_t w[3] = {0, 0, 0};

    void set(int b) { w[b >> 6] |= (1ULL << (b & 63)); }
    bool has(int b) const { return (w[b >> 6] >> (b & 63)) & 1ULL; }
    int popcount() const {
        return __builtin_popcountll(w[0]) + __builtin_popcountll(w[1]) + __builtin_popcountll(w[2]);
    }
    bool overlaps(const Bits192& o) const {
        return ((w[0] & o.w[0]) | (w[1] & o.w[1]) | (w[2] & o.w[2])) != 0;
    }
    Bits192 operator|(const Bits192& o) const {
        return {{w[0] | o.w[0], w[1] | o.w[1], w[2] | o.w[2]}};
    }
    std::vector<int> to_vec(int nmax) const {
        std::vector<int> out;
        for (int b = 1; b <= nmax; ++b)
            if (has(b)) out.push_back(b);
        return out;
    }
};

struct Entry {
    i64 num;
    int cnt;
    Bits192 pos;
    Bits192 neg;
};

static i128 gcd128(i128 a, i128 b) {
    if (a < 0) a = -a;
    if (b < 0) b = -b;
    while (b) {
        i128 t = a % b;
        a = b;
        b = t;
    }
    return a;
}

static i128 lcm128(i128 a, i128 b) {
    if (a == 0 || b == 0) return 0;
    i128 g = gcd128(a, b);
    i128 q = a / g;
    if (q > ((i128)2000000000000LL) / b) throw std::overflow_error("LCM exceeded 2e12 guard");
    return q * b;
}

static int vp(i128 x, int p) {
    int c = 0;
    while (x % p == 0) {
        x /= p;
        ++c;
    }
    return c;
}

static void add_primes(i128 x, std::vector<int>& out) {
    for (int f = 2; (i128)f * f <= x; f += (f == 2 ? 1 : 2)) {
        if (x % f == 0) {
            out.push_back(f);
            while (x % f == 0) x /= f;
        }
    }
    if (x > 1) out.push_back((int)x);
}

static void dedup_max(std::vector<Entry>& v) {
    std::sort(v.begin(), v.end(), [](const Entry& a, const Entry& b) {
        if (a.num != b.num) return a.num < b.num;
        return a.cnt > b.cnt;
    });
    size_t w = 0;
    for (size_t i = 0; i < v.size(); ++i) {
        if (w == 0 || v[i].num != v[w - 1].num) {
            v[w++] = v[i];
        }
    }
    v.resize(w);
}

static void expand_item_signed(std::vector<Entry>& v, int d, i64 w) {
    size_t sz = v.size();
    v.reserve(sz * 3);
    for (size_t i = 0; i < sz; ++i) {
        Entry e1 = v[i];
        e1.num += w;
        e1.cnt += 1;
        e1.pos.set(d);
        v.push_back(e1);

        Entry e2 = v[i];
        e2.num -= w;
        e2.cnt += 1;
        e2.neg.set(d);
        v.push_back(e2);
    }
    dedup_max(v);
}

static void fold_nonneg(std::vector<Entry>& v) {
    for (auto& e : v) {
        if (e.num < 0) {
            e.num = -e.num;
            std::swap(e.pos, e.neg);
        }
    }
    dedup_max(v);
}

struct SolveOut {
    int ans;
    Bits192 pos;
    Bits192 neg;
    size_t max_states;
    i64 max_D;
};

static SolveOut solve_a386820(int n, int mode) {
    // mode 0: fold non-negative states + largest prime tie-break
    // mode 1: full signed states + reverse S order + smallest prime tie-break
    std::vector<int> rem(n);
    std::iota(rem.begin(), rem.end(), 1);
    i128 D = 1;
    std::vector<Entry> dp = {{0, 0, Bits192{}, Bits192{}}};
    size_t max_states = 1;
    i64 max_D = 1;

    while (!rem.empty() || D > 1) {
        std::vector<int> primes;
        add_primes(D, primes);
        for (int d : rem) add_primes(d, primes);
        std::sort(primes.begin(), primes.end());
        primes.erase(std::unique(primes.begin(), primes.end()), primes.end());

        if (primes.empty()) {
            for (int d : rem) {
                expand_item_signed(dp, d, 1);
                if (mode == 0) fold_nonneg(dp);
            }
            rem.clear();
            break;
        }

        bool has_best = false;
        int best_cat = 0, best_len = 0, best_p = 0, best_e = 0, best_e2 = 0;
        i128 best_m1 = 0, best_m2 = 0, best_Dnew = 0, best_LS = 0;
        std::vector<int> best_S;

        for (int p : primes) {
            int e = vp(D, p);
            for (int d : rem) e = std::max(e, vp(d, p));
            std::vector<int> S;
            int e2 = 0;
            bool D_has = (vp(D, p) == e);
            if (!D_has) e2 = std::max(e2, vp(D, p));
            for (int d : rem) {
                int v = vp(d, p);
                if (v == e) S.push_back(d);
                else e2 = std::max(e2, v);
            }
            i128 step = 1;
            for (int t = 0; t < e - e2; ++t) step *= p;

            int cat = D_has ? 1 : 0;
            int lenS = (!D_has) ? (int)S.size() : (S.empty() ? 0 : 1);
            i128 m1 = 0, m2 = 0, D_new = 0, LS = 1;
            if (!D_has) {
                for (int d : S) LS = lcm128(LS, d);
                i128 D_loc = LS / step;
                D_new = lcm128(D, D_loc);
                m1 = D_new;
                m2 = D_loc;
            } else {
                LS = D;
                for (int d : S) LS = lcm128(LS, d);
                D_new = LS / step;
                m1 = D_new;
                m2 = LS;
            }
            int tie_p = (mode == 0) ? -p : p;
            auto cur_sc = std::make_tuple(cat, lenS, m1, m2, tie_p);
            auto best_sc = std::make_tuple(best_cat, best_len, best_m1, best_m2, (mode == 0) ? -best_p : best_p);
            if (!has_best || cur_sc < best_sc) {
                has_best = true;
                best_cat = cat;
                best_len = lenS;
                best_m1 = m1;
                best_m2 = m2;
                best_p = p;
                best_e = e;
                best_e2 = e2;
                best_Dnew = D_new;
                best_LS = LS;
                best_S = std::move(S);
            }
        }

        std::vector<int> next_rem;
        next_rem.reserve(rem.size());
        for (int d : rem)
            if (vp(d, best_p) < best_e) next_rem.push_back(d);
        rem.swap(next_rem);

        // Exact integer upper bound on |num| achievable from all remaining elements in `rem`:
        // sum_{d in rem} (D_new / d) <= floor(D_new * sum ceil(2^40/d) / 2^40) + 1
        static constexpr i128 BSCALE = ((i128)1) << 40;
        i128 sum_rem_up = 0;
        for (int d : rem) sum_rem_up += (BSCALE + d - 1) / d;
        i64 max_abs_after = (i64)((best_Dnew * sum_rem_up) / BSCALE) + 2;

        if (mode == 1) std::reverse(best_S.begin(), best_S.end());
        i128 step = 1;
        for (int t = 0; t < best_e - best_e2; ++t) step *= best_p;

        if (best_cat == 0) {
            std::vector<Entry> loc = {{0, 0, Bits192{}, Bits192{}}};
            for (int d : best_S) {
                i64 w = (i64)(best_LS / d);
                expand_item_signed(loc, d, w);
            }
            std::vector<Entry> loc_red;
            loc_red.reserve(loc.size());
            for (auto& e : loc) {
                if (e.num % (i64)step == 0) {
                    e.num /= (i64)step;
                    loc_red.push_back(e);
                }
            }
            i128 D_loc = best_LS / step;
            i64 m1 = (i64)(best_Dnew / D);
            i64 m2 = (i64)(best_Dnew / D_loc);
            std::vector<Entry> ndp;
            ndp.reserve(std::min<size_t>(dp.size() * loc_red.size() + 16, 600000));
            for (const auto& a : dp) {
                i64 base = a.num * m1;
                for (const auto& b : loc_red) {
                    i64 raw = base + b.num * m2;
                    if (std::abs(raw) > max_abs_after) continue;
                    Entry ne;
                    ne.num = raw;
                    ne.cnt = a.cnt + b.cnt;
                    ne.pos = a.pos | b.pos;
                    ne.neg = a.neg | b.neg;
                    if (mode == 0 && ne.num < 0) {
                        ne.num = -ne.num;
                        std::swap(ne.pos, ne.neg);
                    }
                    ndp.push_back(ne);
                    if (ndp.size() >= 500000) dedup_max(ndp);
                }
            }
            dedup_max(ndp);
            dp.swap(ndp);
            D = best_Dnew;
        } else {
            i64 mD = (i64)(best_LS / D);
            for (auto& e : dp) e.num *= mD;
            for (int d : best_S) {
                i64 w = (i64)(best_LS / d);
                expand_item_signed(dp, d, w);
            }
            std::vector<Entry> ndp;
            ndp.reserve(dp.size());
            for (auto& e : dp) {
                if (e.num % (i64)step == 0) {
                    e.num /= (i64)step;
                    if (std::abs(e.num) <= max_abs_after) ndp.push_back(e);
                }
            }
            if (mode == 0) fold_nonneg(ndp);
            else dedup_max(ndp);
            dp.swap(ndp);
            D = best_Dnew;
        }
        max_states = std::max(max_states, dp.size());
        max_D = std::max(max_D, (i64)D);
    }

    for (const auto& e : dp) {
        if (e.num == 0) return {e.cnt, e.pos, e.neg, max_states, max_D};
    }
    return {0, Bits192{}, Bits192{}, max_states, max_D};
}

static bool verify_witness_gmp(int n, int ans, const Bits192& pos, const Bits192& neg) {
    if (ans == 0) return pos.popcount() == 0 && neg.popcount() == 0;
    if (pos.overlaps(neg)) return false;
    if (pos.popcount() + neg.popcount() != ans) return false;
    auto va = pos.to_vec(n);
    auto vb = neg.to_vec(n);
    if (va.empty() || vb.empty()) return false;
    mpq_class sa = 0, sb = 0;
    for (int x : va) sa += mpq_class(1, x);
    for (int x : vb) sb += mpq_class(1, x);
    sa.canonicalize();
    sb.canonicalize();
    return sa == sb;
}

int main(int argc, char** argv) {
    int NMAX = (argc > 1) ? std::stoi(argv[1]) : 180;
    if (NMAX > 191) throw std::runtime_error("Bits192 supports up to n=191");

    const std::vector<int> OEIS = {
        0,0,0,0,0,4,4,4,4,4,4,6,6,6,9,9,9,11,11,11,14,14,14,17,17,17,17,18,18,19,19,19,
        22,22,23,24,24,24,24,24,24,25,25,26,27,27,27,30,30,30,30,34,34,36,37,38,38,38,38,
        39,39,39,40,40,41,42,42,46,46,47,47,48,48,48,51,55,56,57,57
    };

    std::vector<SolveOut> resA(NMAX + 1), resB(NMAX + 1);
    std::vector<std::string> errs(NMAX + 1);
    auto t0 = std::chrono::steady_clock::now();

    #pragma omp parallel for schedule(dynamic)
    for (int n = 1; n <= NMAX; ++n) {
        try {
            resA[n] = solve_a386820(n, 0);
            resB[n] = solve_a386820(n, 1);
        } catch (const std::exception& e) {
            errs[n] = e.what();
        }
    }

    for (int n = 1; n <= NMAX; ++n) {
        if (!errs[n].empty()) throw std::runtime_error("Error at n=" + std::to_string(n) + ": " + errs[n]);
        if (resA[n].ans != resB[n].ans) {
            throw std::runtime_error("Solver A/B mismatch at n=" + std::to_string(n));
        }
        if (!verify_witness_gmp(n, resA[n].ans, resA[n].pos, resA[n].neg)) {
            throw std::runtime_error("Invalid Solver A witness at n=" + std::to_string(n));
        }
        if (!verify_witness_gmp(n, resB[n].ans, resB[n].pos, resB[n].neg)) {
            throw std::runtime_error("Invalid Solver B witness at n=" + std::to_string(n));
        }
        if (n >= 2 && resA[n].ans < resA[n - 1].ans) {
            throw std::runtime_error("Non-monotonic at n=" + std::to_string(n));
        }
        if (n <= (int)OEIS.size() && resA[n].ans != OEIS[n - 1]) {
            throw std::runtime_error("Mismatch with OEIS at n=" + std::to_string(n));
        }
    }

    double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
    std::cout << "=== A386820 Dual-Verified n=1.." << NMAX << " in " << dt << "s ===" << std::endl;
    for (int n : {79, 80, 100, 120, 140, 160, 180}) {
        if (n <= NMAX) {
            std::cout << "  A386820(" << n << ") = " << resA[n].ans
                      << "  (max_states A=" << resA[n].max_states << ", B=" << resB[n].max_states
                      << ", max_D=" << resA[n].max_D << ")" << std::endl;
        }
    }

    std::ofstream out("/home/antigravity/erdos_straus_lab/discoveries/a386820_results.txt");
    for (int n = 1; n <= NMAX; ++n) {
        auto va = resA[n].pos.to_vec(n);
        auto vb = resA[n].neg.to_vec(n);
        out << n << " " << resA[n].ans << " [";
        for (size_t i = 0; i < va.size(); ++i) out << (i ? "," : "") << va[i];
        out << "] [";
        for (size_t i = 0; i < vb.size(); ++i) out << (i ? "," : "") << vb[i];
        out << "]\n";
    }
    std::cout << "Saved discoveries/a386820_results.txt (n = 1.." << NMAX << ")" << std::endl;
    return 0;
}
