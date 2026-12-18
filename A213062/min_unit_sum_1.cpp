// Exact solver & dual verifier for OEIS A213062:
//   a(n) = min { x_1 + ... + x_n : 1 <= x_1 < ... < x_n, sum 1/x_i = 1 }.
//
// Solver A: Decreasing-prime-group DP. Candidate denominators are grouped by their largest
//   prime factor p, processed from the largest p downwards. After a group G_p is finished no
//   later denominator contains p, so any remaining fraction whose reduced denominator is
//   divisible by p is dead and discarded. Transitions are pruned by two exact bounds:
//     (1) Cauchy-Schwarz:  (sum x)(sum 1/x) > r^2 for r >= 2 distinct positive integers;
//     (2) an upward-rounded 0-1 knapsack envelope of the largest reciprocal sum reachable with
//         exactly r remaining denominators of total size <= S (stage-aware per prime group).
//   All fractions are exact 128-bit rationals; an exception is thrown (never a silent drop)
//   if a denominator would exceed 2^112.
// Solver B: the same group-elimination principle but with reversed item order, a looser
//   budget (opt + 12), a different knapsack scale (2^40) and only the global envelope.
// Solver C: a plain branch-and-bound search over increasing denominators with GMP rationals,
//   proving that no representation with sum <= a(n) - 1 exists (small n).
// Every witness is re-verified with GMP rationals.

#include <gmpxx.h>
#include <omp.h>

#include <algorithm>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

using i128 = __int128_t;
using u128 = __uint128_t;
using i64 = int64_t;

static const i128 DEN_LIMIT = ((i128)1) << 112;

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

struct Frac {
    i128 num, den;
};

static Frac sub_unit(const Frac& f, int x) {
    i128 g = gcd128(f.den, (i128)x);
    i128 bx = f.den / g;
    if (bx > DEN_LIMIT / x) throw std::overflow_error("Frac128 denominator overflow");
    i128 nnum = f.num * (x / g) - bx;
    if (nnum < 0) return {-1, 1};
    i128 nden = bx * x;
    if (nnum == 0) return {0, 1};
    i128 g2 = gcd128(nnum, nden);
    return {nnum / g2, nden / g2};
}

struct Key {
    i128 num, den;
    int k;
    bool operator==(const Key& o) const { return num == o.num && den == o.den && k == o.k; }
};

struct KeyHash {
    size_t operator()(const Key& key) const {
        uint64_t a = (uint64_t)key.num ^ ((uint64_t)(key.num >> 64) * 0x9E3779B97F4A7C15ULL);
        uint64_t b = (uint64_t)key.den ^ ((uint64_t)(key.den >> 64) * 0xC2B2AE3D27D4EB4FULL);
        uint64_t h = a * 0x9E3779B97F4A7C15ULL ^ (b + 0x165667B19E3779F9ULL + (h_shift(a)));
        h ^= (uint64_t)key.k * 0xFF51AFD7ED558CCDULL;
        h ^= h >> 33;
        return (size_t)h;
    }
    static uint64_t h_shift(uint64_t a) { return (a << 6) + (a >> 2); }
};

struct Val {
    int s;
    int node;
};

struct Node {
    int prev;
    int x;
};

static std::vector<int> LPF;

static void build_lpf(int lim) {
    LPF.assign(lim + 1, 0);
    for (int i = 2; i <= lim; ++i) {
        if (LPF[i] == 0) {
            for (int j = i; j <= lim; j += i) LPF[j] = i;  // overwritten by larger primes later
        }
    }
}

struct Result {
    int sum;
    std::vector<int> witness;
    size_t peak_states;
};

// Generic group-elimination DP. mode 0 = Solver A, mode 1 = Solver B.
static Result solve_group_dp(int N, int Smax, int mode) {
    const int base = N * (N + 1) / 2 - 1;  // minimal sum of the other N-1 denominators (2..N)
    const int Xmax = Smax - base;
    if (Xmax < 2) return {-1, {}, 0};

    // Usable primes: p <= Xmax/2 (a prime p > Xmax/2 divides only the single candidate p itself).
    std::vector<int> primes;
    for (int p = 2; p <= Xmax / 2; ++p)
        if (LPF[p] == p) primes.push_back(p);
    const int m = (int)primes.size();
    std::vector<std::vector<int>> groups(m);
    for (int j = 0; j < m; ++j) {
        int p = primes[j];
        for (int x = p; x <= Xmax; x += p)
            if (LPF[x] == p) groups[j].push_back(x);
    }

    const int SHIFT = (mode == 0) ? 52 : 40;
    const u128 SCALE = (u128)1 << SHIFT;
    const int R = N, S = Smax;
    auto idx = [&](int r, int s) { return (size_t)r * (S + 1) + s; };

    // snaps[j] = envelope using groups[0..j-1] (prefix-max over s). Mode 1 keeps only the global one.
    std::vector<std::vector<i64>> snaps;
    {
        std::vector<i64> dp((size_t)(R + 1) * (S + 1), -1);
        dp[idx(0, 0)] = 0;
        auto snapshot = [&]() {
            std::vector<i64> sn(dp);
            for (int r = 0; r <= R; ++r)
                for (int s = 1; s <= S; ++s) sn[idx(r, s)] = std::max(sn[idx(r, s)], sn[idx(r, s - 1)]);
            return sn;
        };
        if (mode == 0) snaps.push_back(snapshot());
        for (int j = 0; j < m; ++j) {
            for (int x : groups[j]) {
                i64 w = (i64)((SCALE + (u128)x - 1) / (u128)x);
                for (int r = R; r >= 1; --r)
                    for (int s = S; s >= x; --s) {
                        i64 prev = dp[idx(r - 1, s - x)];
                        if (prev >= 0 && prev + w > dp[idx(r, s)]) dp[idx(r, s)] = prev + w;
                    }
            }
            if (mode == 0) snaps.push_back(snapshot());
        }
        if (mode == 1) snaps.push_back(snapshot());
    }
    auto env = [&](int snap_j) -> const std::vector<i64>& { return (mode == 0) ? snaps[snap_j] : snaps[0]; };
    auto max_prime_upto = [&](int snap_j) { return (mode == 0) ? (snap_j > 0 ? primes[snap_j - 1] : 1) : Xmax; };

    auto feasible = [&](const Frac& f, int rem, int remS, int snap_j) -> bool {
        if (rem < 0 || remS < 0) return false;
        if (rem == 0) return f.num == 0;
        if (f.num <= 0) return false;
        if (rem == 1) {
            if (f.num != 1 || f.den > remS || f.den < 2 || f.den > Xmax) return false;
            return LPF[(int)f.den] <= max_prime_upto(snap_j);
        }
        if (f.num * (i128)remS <= (i128)rem * rem * f.den) return false;  // Cauchy-Schwarz (strict)
        i64 mr = env(snap_j)[idx(rem, remS)];
        if (mr < 0) return false;
        if (f.den <= (((i128)1) << 68)) {
            if ((u128)f.den * (u128)mr < ((u128)f.num << SHIFT)) return false;
        }
        return true;
    };

    std::vector<Node> nodes;
    nodes.reserve(1 << 16);
    std::unordered_map<Key, Val, KeyHash> cur;
    cur.reserve(1 << 12);
    cur[{1, 1, 0}] = {0, -1};
    size_t peak = 1;
    int budget = Smax;

    for (int j = m - 1; j >= 0; --j) {
        std::vector<int> items = groups[j];
        if (mode == 1) std::reverse(items.begin(), items.end());
        const int snap_in = j + 1;  // groups[0..j] still available (superset of what remains)
        for (int x : items) {
            std::vector<std::pair<Key, Val>> snap(cur.begin(), cur.end());
            for (auto& kv : snap) {
                const Key& key = kv.first;
                if (key.k >= N || key.num == 0) continue;
                int s2 = kv.second.s + x;
                if (s2 > budget) continue;
                Frac nf = sub_unit({key.num, key.den}, x);
                if (nf.num < 0) continue;
                int k2 = key.k + 1;
                if (!feasible(nf, N - k2, budget - s2, snap_in)) continue;
                Key nk{nf.num, nf.den, k2};
                auto it = cur.find(nk);
                if (it == cur.end() || s2 < it->second.s) {
                    nodes.push_back({kv.second.node, x});
                    cur[nk] = {s2, (int)nodes.size() - 1};
                    if (nf.num == 0 && k2 == N && s2 < budget) budget = s2;
                }
            }
            peak = std::max(peak, cur.size());
        }
        // End of group: eliminate prime p_j from all denominators.
        const int p = primes[j];
        const int snap_out = j;
        std::unordered_map<Key, Val, KeyHash> nxt;
        nxt.reserve(cur.size() * 2 + 16);
        for (auto& kv : cur) {
            if (kv.first.den % p == 0) continue;
            Frac f{kv.first.num, kv.first.den};
            if (!feasible(f, N - kv.first.k, budget - kv.second.s, (mode == 0) ? snap_out : 0)) continue;
            nxt.emplace(kv.first, kv.second);
        }
        cur.swap(nxt);
    }

    auto it = cur.find({0, 1, N});
    if (it == cur.end()) return {-1, {}, peak};
    std::vector<int> w;
    for (int nd = it->second.node; nd >= 0; nd = nodes[nd].prev) w.push_back(nodes[nd].x);
    std::sort(w.begin(), w.end());
    return {it->second.s, w, peak};
}

static bool verify_witness(const std::vector<int>& w, int N, int sum) {
    if ((int)w.size() != N) return false;
    mpq_class tot = 0;
    long long s = 0;
    for (size_t i = 0; i < w.size(); ++i) {
        if (w[i] < 1) return false;
        if (i > 0 && w[i] <= w[i - 1]) return false;
        tot += mpq_class(1, w[i]);
        s += w[i];
    }
    tot.canonicalize();
    return tot == 1 && s == sum;
}

// Best split of an (N-1)-term witness into an N-term witness via 1/d = 1/(d+u) + 1/(d+d^2/u).
static std::vector<int> best_split(const std::vector<int>& w) {
    std::vector<int> best;
    long long best_sum = -1;
    for (size_t i = 0; i < w.size(); ++i) {
        long long d = w[i];
        for (long long u = 1; u < d; ++u) {
            if ((d * d) % u) continue;
            long long a = d + u, b = d + d * d / u;
            bool clash = false;
            for (size_t t = 0; t < w.size(); ++t)
                if (t != i && (w[t] == a || w[t] == b)) clash = true;
            if (clash) continue;
            long long tot = 0;
            for (int v : w) tot += v;
            tot += a + b - d;
            if (best_sum < 0 || tot < best_sum) {
                best_sum = tot;
                best.clear();
                for (size_t t = 0; t < w.size(); ++t)
                    if (t != i) best.push_back(w[t]);
                best.push_back((int)a);
                best.push_back((int)b);
                std::sort(best.begin(), best.end());
            }
        }
    }
    return best;
}

// Solver C: plain branch-and-bound. Returns true if some representation with r terms,
// all >= lo, total <= B exists.
static bool bnb_exists(const mpq_class& f, int r, long lo, long B) {
    if (r == 1) {
        if (f.get_num() != 1) return false;
        mpz_class d = f.get_den();
        return d >= lo && d <= B;
    }
    // Cauchy-Schwarz: f * B > r^2 required
    if (f * mpq_class(B) <= mpq_class(r * r)) return false;
    mpz_class q = f.get_den() / f.get_num();
    long xmin = std::max<long>(lo, q.get_si() + 1);
    for (long x = xmin;; ++x) {
        if ((long)r * x + (long)r * (r - 1) / 2 > B) break;
        if (mpq_class(mpz_class((long)r), mpz_class(x)) < f) break;  // even r copies of 1/x cannot reach f
        mpq_class nf = f - mpq_class(mpz_class(1L), mpz_class(x));
        nf.canonicalize();
        if (nf <= 0) continue;
        if (bnb_exists(nf, r - 1, x + 1, B - x)) return true;
    }
    return false;
}

int main(int argc, char** argv) {
    int NMAX = (argc > 1) ? std::stoi(argv[1]) : 38;
    int BNB_MAX = (argc > 2) ? std::stoi(argv[2]) : 16;
    const std::vector<int> OEIS = {1, 0, 11, 24, 38, 50, 71, 87, 106, 127, 151, 185,
                                   211, 249, 288, 325, 364, 406, 459, 508, 550, 613, 676, 728};
    build_lpf(4000);

    std::vector<int> opt(NMAX + 1, -1);
    std::vector<std::vector<int>> wit(NMAX + 1);
    opt[1] = 1;
    wit[1] = {1};
    opt[2] = 0;

    std::cout << "=== Solver A (decreasing-prime-group DP) ===" << std::endl;
    std::vector<int> prev = {2, 3, 6};
    for (int N = 3; N <= NMAX; ++N) {
        auto t0 = std::chrono::steady_clock::now();
        std::vector<int> cons = (N == 3) ? prev : best_split(wit[N - 1]);
        int Smax = 0;
        for (int v : cons) Smax += v;
        if (!verify_witness(cons, N, Smax)) throw std::runtime_error("constructive witness invalid");
        Result r = solve_group_dp(N, Smax, 0);
        if (r.sum < 0) throw std::runtime_error("Solver A found nothing within constructive bound");
        if (!verify_witness(r.witness, N, r.sum)) throw std::runtime_error("Solver A witness invalid");
        opt[N] = r.sum;
        wit[N] = r.witness;
        double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        std::cout << "  a(" << N << ") = " << r.sum << "  (constructive " << Smax << ", peak states "
                  << r.peak_states << ", " << dt << "s)" << std::endl;
        if (N <= (int)OEIS.size() && OEIS[N - 1] != r.sum)
            throw std::runtime_error("Mismatch with published OEIS value at n=" + std::to_string(N));
    }

    std::cout << "=== Solver B (reversed order, budget opt+12, global envelope, scale 2^40) ===" << std::endl;
    std::vector<int> optB(NMAX + 1, -1);
    std::vector<std::string> errB(NMAX + 1);
#pragma omp parallel for schedule(dynamic)
    for (int N = 3; N <= NMAX; ++N) {
        try {
            Result r = solve_group_dp(N, opt[N] + 12, 1);
            if (r.sum >= 0 && verify_witness(r.witness, N, r.sum)) optB[N] = r.sum;
        } catch (const std::exception& e) {
            errB[N] = e.what();
        }
    }
    for (int N = 3; N <= NMAX; ++N) {
        if (!errB[N].empty()) throw std::runtime_error("Solver B error at n=" + std::to_string(N) + ": " + errB[N]);
        if (optB[N] != opt[N]) throw std::runtime_error("Solver A/B disagreement at n=" + std::to_string(N));
    }
    std::cout << "  Solver B agrees with Solver A on all n = 3.." << NMAX << std::endl;

    std::cout << "=== Solver C (plain branch-and-bound, no sum <= a(n)-1 exists) n=3.." << BNB_MAX << " ===" << std::endl;
    std::vector<int> okC(BNB_MAX + 1, 0);
#pragma omp parallel for schedule(dynamic)
    for (int N = 3; N <= std::min(BNB_MAX, NMAX); ++N) {
        okC[N] = bnb_exists(mpq_class(1), N, 2L, (long)opt[N] - 1) ? -1 : 1;
    }
    for (int N = 3; N <= std::min(BNB_MAX, NMAX); ++N)
        if (okC[N] != 1) throw std::runtime_error("Solver C found a smaller sum at n=" + std::to_string(N));
    std::cout << "  Solver C confirms optimality for n = 3.." << std::min(BNB_MAX, NMAX) << std::endl;

    std::ofstream out("/home/antigravity/erdos_straus_lab/discoveries/a213062_results.txt");
    for (int N = 1; N <= NMAX; ++N) {
        out << N << " " << opt[N] << " [";
        for (size_t i = 0; i < wit[N].size(); ++i) out << (i ? "," : "") << wit[N][i];
        out << "]\n";
    }
    std::cout << "Saved discoveries/a213062_results.txt (n = 1.." << NMAX << ")" << std::endl;
    return 0;
}
