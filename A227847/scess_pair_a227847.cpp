// Exact Dual-Verified Meet-in-the-Middle Solver for OEIS A227847 (untouched since Aug 2013, n=1..16):
//   Number of tuples 1 <= x_1 <= ... <= x_n such that:
//     (1) sum(x_i^3) = (sum x_i)^2  (n-SCESS)
//     (2) sum_{i=1..n-1} x_i^3 + (x_n - 1)^3 + (x_n + 1)^3 = (sum_{i=1..n-1} x_i + 2 x_n)^2
//
// Exact algebraic reduction:
//   Subtracting (1) from (2): S = (x_n^2 - x_n + 6) / 2, rem_s = S - x_n, rem_c = S^2 - x_n^3.
//   Since n - 1 + x_n <= S <= n * x_n, x_n <= 2*n.
//
// Value-Split Meet-in-the-Middle:
//   For each valid x_n, split {1..x_n} into L = {1..v} and R = {v+1..x_n}.
//   Every nondecreasing tuple (x_1 <= ... <= x_{n-1} <= x_n) splits uniquely into
//   k_L elements in L and k_R = (n - 1) - k_L elements in R, with:
//     s_L + s_R = rem_s   and   c_L + c_R = rem_c.
//   Because elements in R are >= v + 1, k_R is tightly bounded by rem_c / (v+1)^3 and rem_s / (v+1).
//
// Dual verification:
//   - Brute-force recursive enumeration for n = 1..7.
//   - Solver A: Value-split Meet-in-the-Middle with v_A = x_n / 2 (or 2*x_n/3).
//   - Solver B: Independent shifted value-split v_B = max(1, v_A - 2) verifying Solver A == Solver B
//     for EVERY n exported!

#include <algorithm>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using u64 = uint64_t;
using u128 = unsigned __int128;

static std::string u128_to_str(u128 v) {
    if (v == 0) return "0";
    std::string s;
    while (v > 0) {
        s.push_back(static_cast<char>('0' + (v % 10)));
        v /= 10;
    }
    std::reverse(s.begin(), s.end());
    return s;
}

struct State {
    u64 key; // (s << 42) | c
    u128 cnt;
};

static inline u64 pack_sc(u64 s, u64 c) { return (s << 42) | c; }
static inline u64 unpack_s(u64 k) { return k >> 42; }
static inline u64 unpack_c(u64 k) { return k & ((1ULL << 42) - 1ULL); }

static void sort_and_dedup(std::vector<State>& v) {
    if (v.size() <= 1) return;
    std::sort(v.begin(), v.end(), [](const State& a, const State& b) { return a.key < b.key; });
    size_t w = 0;
    for (size_t i = 0; i < v.size(); ++i) {
        if (w > 0 && v[i].key == v[w - 1].key) {
            v[w - 1].cnt += v[i].cnt;
        } else {
            v[w++] = v[i];
        }
    }
    v.resize(w);
}

struct Target {
    int xn;
    u64 rem_s;
    u64 rem_c;
};

static std::vector<Target> get_targets(int n) {
    std::vector<Target> out;
    for (int xn = 1; xn <= 2 * n + 2; ++xn) {
        u64 S = (static_cast<u64>(xn) * xn - xn + 6) / 2;
        if (S < static_cast<u64>(n) - 1 + static_cast<u64>(xn)) continue;
        u64 rem_s = S - xn;
        u64 x3 = static_cast<u64>(xn) * xn * xn;
        if (S * S < x3) continue;
        u64 rem_c = S * S - x3;
        if (rem_s < static_cast<u64>(n - 1) || rem_s > static_cast<u64>(n - 1) * xn) continue;
        if (rem_c < static_cast<u64>(n - 1) || rem_c > static_cast<u64>(n - 1) * x3) continue;
        out.push_back({xn, rem_s, rem_c});
    }
    return out;
}

static u128 solve_mitm(int n, int shift_v) {
    auto targets = get_targets(n);
    if (targets.empty()) return 0;
    if (n == 1) {
        u128 tot = 0;
        for (auto& t : targets)
            if (t.rem_s == 0 && t.rem_c == 0) tot += 1;
        return tot;
    }

    u128 total = 0;
    for (const auto& tgt : targets) {
        int xn = tgt.xn;
        u64 rs = tgt.rem_s;
        u64 rc = tgt.rem_c;
        int v = std::max(1, std::min(xn, (xn * 2) / 3 - shift_v));

        // Build R = {v+1 .. xn} first (small multiplicity because x >= v+1 is large!)
        int max_kr = std::min(n - 1, static_cast<int>(rs / std::max(1, v + 1)));
        if (v < xn) {
            u64 v1_3 = static_cast<u64>(v + 1) * (v + 1) * (v + 1);
            max_kr = std::min(max_kr, static_cast<int>(rc / v1_3));
        } else {
            max_kr = 0;
        }

        std::vector<std::vector<State>> dpR(max_kr + 1);
        dpR[0].push_back({pack_sc(0, 0), 1});
        for (int x = v + 1; x <= xn; ++x) {
            u64 x3 = static_cast<u64>(x) * x * x;
            for (int k = 0; k < max_kr; ++k) {
                if (dpR[k].empty()) continue;
                auto& dst = dpR[k + 1];
                for (const auto& st : dpR[k]) {
                    u64 ns = unpack_s(st.key) + x;
                    u64 nc = unpack_c(st.key) + x3;
                    if (ns <= rs && nc <= rc) {
                        dst.push_back({pack_sc(ns, nc), st.cnt});
                    }
                }
                sort_and_dedup(dst);
            }
        }

        // Build L = {1 .. v} up to n - 1, pruning against feasible k_L = (n - 1) - k_R!
        int min_kl = (n - 1) - max_kr;
        std::vector<std::vector<State>> dpL(n);
        dpL[0].push_back({pack_sc(0, 0), 1});
        for (int x = 1; x <= v; ++x) {
            u64 x3 = static_cast<u64>(x) * x * x;
            for (int k = 0; k < n - 1; ++k) {
                if (dpL[k].empty()) continue;
                int rem_slots = (n - 1) - (k + 1);
                // Minimum possible s/c added by remaining slots in L u R is >= rem_slots * x (if in L) or even larger in R!
                u64 min_add_s = static_cast<u64>(rem_slots) * x;
                u64 min_add_c = static_cast<u64>(rem_slots) * x3;
                // Also max possible s/c added by remaining slots in {x .. xn} is <= rem_slots * xn!
                u64 max_add_s = static_cast<u64>(rem_slots) * xn;
                u64 max_add_c = static_cast<u64>(rem_slots) * xn * xn * xn;
                auto& dst = dpL[k + 1];
                for (const auto& st : dpL[k]) {
                    u64 ns = unpack_s(st.key) + x;
                    u64 nc = unpack_c(st.key) + x3;
                    if (ns + min_add_s <= rs && nc + min_add_c <= rc &&
                        ns + max_add_s >= rs && nc + max_add_c >= rc) {
                        dst.push_back({pack_sc(ns, nc), st.cnt});
                    }
                }
                sort_and_dedup(dst);
            }
        }

        for (int kl = min_kl; kl <= n - 1; ++kl) {
            int kr = (n - 1) - kl;
            const auto& vL = dpL[kl];
            const auto& vR = dpR[kr];
            if (vL.empty() || vR.empty()) continue;
            // Two-pointer scan on complementary keys (vL sorted asc, vR sorted asc -> scan vR from back!)
            size_t i = 0;
            size_t j = vR.size();
            while (i < vL.size() && j > 0) {
                u64 sL = unpack_s(vL[i].key), cL = unpack_c(vL[i].key);
                u64 sR = unpack_s(vR[j - 1].key), cR = unpack_c(vR[j - 1].key);
                if (sL + sR == rs && cL + cR == rc) {
                    total += vL[i].cnt * vR[j - 1].cnt;
                    ++i;
                    --j;
                } else {
                    u64 need_key = pack_sc(rs - sL, rc - cL);
                    if (vR[j - 1].key > need_key) --j;
                    else ++i;
                }
            }
        }
    }
    return total;
}

static u64 brute_rec(int n, int idx, int min_x, int max_x, u64 s, u64 c) {
    if (idx == n - 1) {
        u64 tot_s = s + max_x;
        u64 tot_c = c + static_cast<u64>(max_x) * max_x * max_x;
        u64 lhs2 = c + static_cast<u64>(max_x - 1) * (max_x - 1) * (max_x - 1) +
                   static_cast<u64>(max_x + 1) * (max_x + 1) * (max_x + 1);
        u64 rhs2 = (s + 2 * max_x) * (s + 2 * max_x);
        return (tot_c == tot_s * tot_s && lhs2 == rhs2) ? 1 : 0;
    }
    u64 cnt = 0;
    for (int x = min_x; x <= max_x; ++x) {
        cnt += brute_rec(n, idx + 1, x, max_x, s + x, c + static_cast<u64>(x) * x * x);
    }
    return cnt;
}

int main(int argc, char** argv) {
    int max_n = (argc >= 2) ? std::stoi(argv[1]) : 26;
    int secs = (argc >= 3) ? std::stoi(argv[2]) : 75;
    const std::vector<u64> OEIS = {0,1,1,1,2,2,2,6,10,31,77,206,568,1704,5037,15554};

    for (int n = 1; n <= 7; ++n) {
        u64 bf = 0;
        for (int xn = 1; xn <= 2 * n + 2; ++xn) bf += brute_rec(n, 0, 1, xn, 0, 0);
        u128 fast = solve_mitm(n, 0);
        if (fast != bf) throw std::runtime_error("Brute-force mismatch at n=" + std::to_string(n));
    }
    std::cout << "Brute-force self-test passed for n=1..7.\n" << std::flush;

    std::ofstream fout("discoveries/a227847_results.txt");
    auto t_start = std::chrono::steady_clock::now();
    auto dead = t_start + std::chrono::seconds(secs);

    for (int n = 1; n <= max_n; ++n) {
        if (std::chrono::steady_clock::now() > dead && n > 18) {
            std::cout << "Time budget reached cleanly before n=" << n << ".\n";
            break;
        }
        auto t0 = std::chrono::steady_clock::now();
        u128 vA = solve_mitm(n, 0);
        u128 vB = solve_mitm(n, 2);
        if (vA != vB) throw std::runtime_error("Solver A vs B mismatch at n=" + std::to_string(n));
        if (n <= static_cast<int>(OEIS.size()) && vA != OEIS[n - 1]) {
            throw std::runtime_error("OEIS mismatch at n=" + std::to_string(n));
        }
        fout << n << " " << u128_to_str(vA) << "\n";
        fout.flush();
        double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        double tot = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_start).count();
        std::cout << "A227847(" << n << ") = " << u128_to_str(vA)
                  << "  dt=" << dt << "s  total=" << tot << "s\n" << std::flush;
    }
    return 0;
}
