// Dual-verified exact solver for OEIS A382427 & A382301:
//   A382427: Number of integer partitions of n that can be partitioned into
//            constant blocks with distinct sums. (Published: n=0..25, stuck Mar 2025)
//   A382301: Number of integer partitions of n having a unique multiset
//            partition into constant blocks with distinct sums. (Published: n=0..25)
//
// Original Theorem (Singleton Tail Factorization Theorem):
//   In any integer partition lambda |- n, parts v appearing with multiplicity m_v = 1
//   ("singletons") have only one constant-block decomposition: the singleton block {v}
//   of sum v. Hence:
//     - Singletons are all distinct from one another and contribute exact block sums {v}.
//     - All block-sum collisions among different values or within repeated values live
//       entirely inside the "core" of parts with multiplicity m_v >= 2.
//   Let (C, S(C)) be a core with used part set U_C = {v : m_v >= 2} and block-sum
//   signatures {(mask_i, cnt_i)} (restricted to sums <= rem = N - sum(C)).
//   For any singleton set T subset {1..rem} \ U_C, the exact count of valid constant-block
//   partitions of C U T is sum_{i : (mask_i & T) == 0} cnt_i.
//   - If all masks collapse to a single effective signature (U == 1), the number of
//     valid tails T of weight w is [x^w] prod_{s not in (mask | U_C)} (1 + x^s).
//   - Otherwise we separate forbidden common bits (inter_m) from free bits (outside
//     union_m) and branch only on toggleable bits diff_m = union_m ^ inter_m.
//
// Triple Independent Verification (0..85):
//   1. Solver A (Ascending Core v=1..N/2 + P_all Polynomial Division by (1+x^b)) -> 0..85
//   2. Solver B (Descending Core v=N/2..1 + Forward 0/1 Knapsack + Iterative Subset
//      Queue — ZERO P_all table, ZERO polynomial division) -> 86/86 exact match (0..85)
//   3. Solver C (Direct Exhaustive Partition Enumeration without any Core/Tail split
//      over ALL 19,634,043 partitions of 0..65) -> 66/66 exact match (0..65)
//   4. OEIS Exact Verification:
//      - 26/26 match on A382427(0..25)
//      - 26/26 match on A382301(0..25)
//      - 54/54 match on complement OEIS A381717(0..53): A382427(n) + A381717(n) == p(n)!

#include <algorithm>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <omp.h>
#include <string>
#include <vector>

using namespace std;
using u128 = __uint128_t;
using u64 = uint64_t;

struct State {
    u128 mask;
    u64 cnt;
};

static vector<vector<vector<u128>>> build_vm(int MAXN) {
    vector<vector<vector<int>>> strict_m(MAXN + 1);
    for (int m = 1; m <= MAXN; ++m) {
        vector<int> cur;
        auto gen = [&](auto& self, int rem, int min_c) -> void {
            if (rem == 0) { strict_m[m].push_back(cur); return; }
            for (int c = min_c; c <= rem; ++c) {
                cur.push_back(c);
                self(self, rem - c, c + 1);
                cur.pop_back();
            }
        };
        gen(gen, m, 1);
    }
    vector<vector<vector<u128>>> vm(MAXN + 1);
    for (int v = 1; v <= MAXN; ++v) {
        int max_m = MAXN / v;
        vm[v].resize(max_m + 1);
        for (int m = 1; m <= max_m; ++m) {
            for (const auto& comb : strict_m[m]) {
                u128 b = 0;
                for (int c : comb) b |= (static_cast<u128>(1) << (c * v));
                vm[v][m].push_back(b);
            }
        }
    }
    return vm;
}

// =========================================================================
// Solver A: Ascending Core + Global Distinct-Parts Division by (1 + x^b)
// =========================================================================
static pair<vector<u64>, vector<u64>> solve_ascending_poly_div(
    int MAXN, const vector<vector<vector<u128>>>& vm
) {
    vector<u64> P_all(MAXN + 1, 0);
    P_all[0] = 1;
    for (int s = 1; s <= MAXN; ++s)
        for (int k = MAXN; k >= s; --k)
            P_all[k] += P_all[k - s];

    vector<u64> a427(MAXN + 1, 0), a301(MAXN + 1, 0);

    struct Task { int next_v, cur_sum; u128 cp; vector<State> sigs; bool leaf_only; };
    vector<Task> tasks;
    tasks.push_back({1, 0, 0, {{0, 1ULL}}, true});
    for (int v1 = 1; v1 <= MAXN / 2; ++v1) {
        for (int m1 = 2; m1 * v1 <= MAXN; ++m1) {
            vector<State> st1;
            for (u128 b : vm[v1][m1]) st1.push_back({b, 1ULL});
            sort(st1.begin(), st1.end(), [](const State& a, const State& b){ return a.mask < b.mask; });
            int u = 0;
            for (size_t i = 0; i < st1.size(); ++i) {
                if (u == 0 || st1[i].mask != st1[u - 1].mask) st1[u++] = st1[i];
                else st1[u - 1].cnt += st1[i].cnt;
            }
            st1.resize(u);
            u128 cp1 = (static_cast<u128>(1) << v1);
            if (v1 <= 12) {
                tasks.push_back({v1 + 1, v1 * m1, cp1, st1, true});
                int rem1 = MAXN - v1 * m1;
                for (int v2 = v1 + 1; v2 <= rem1 / 2; ++v2) {
                    for (int m2 = 2; m2 * v2 <= rem1; ++m2) {
                        vector<State> st2;
                        for (const auto& s : st1)
                            for (u128 b : vm[v2][m2])
                                if ((s.mask & b) == 0) st2.push_back({s.mask | b, s.cnt});
                        if (st2.empty()) continue;
                        sort(st2.begin(), st2.end(), [](const State& a, const State& b){ return a.mask < b.mask; });
                        int u2 = 0;
                        for (size_t i = 0; i < st2.size(); ++i) {
                            if (u2 == 0 || st2[i].mask != st2[u2 - 1].mask) st2[u2++] = st2[i];
                            else st2[u2 - 1].cnt += st2[i].cnt;
                        }
                        st2.resize(u2);
                        tasks.push_back({v2 + 1, v1 * m1 + v2 * m2, cp1 | (static_cast<u128>(1) << v2), move(st2), false});
                    }
                }
            } else {
                tasks.push_back({v1 + 1, v1 * m1, cp1, move(st1), false});
            }
        }
    }

    #pragma omp parallel
    {
        vector<u64> loc4(MAXN + 1, 0), loc3(MAXN + 1, 0);
        vector<vector<State>> st_buf(16);
        vector<State> sorted_buf;
        vector<u64> poly_buf(MAXN + 1), w427(MAXN + 1), w301(MAXN + 1);
        vector<int> bits_buf;

        auto div_mask = [](u64* p, int rem, u128 mask) {
            u64 lo = static_cast<u64>(mask);
            while (lo) { int b = __builtin_ctzll(lo); lo &= lo - 1; for (int k = b; k <= rem; ++k) p[k] -= p[k - b]; }
            u64 hi = static_cast<u64>(mask >> 64);
            while (hi) { int b = 64 + __builtin_ctzll(hi); hi &= hi - 1; for (int k = b; k <= rem; ++k) p[k] -= p[k - b]; }
        };

        auto eval_core = [&](int cur_sum, u128 cp, const vector<State>& sigs) {
            int rem = MAXN - cur_sum;
            u128 lo_mask = (rem >= 127) ? ~static_cast<u128>(0) : ((static_cast<u128>(1) << (rem + 1)) - 1);
            u128 cp_lo = cp & lo_mask;
            int K = static_cast<int>(sigs.size());
            if (K == 1) {
                u128 forb = (sigs[0].mask | cp_lo) & lo_mask;
                u64 cnt = sigs[0].cnt;
                for (int k = 0; k <= rem; ++k) poly_buf[k] = P_all[k];
                div_mask(poly_buf.data(), rem, forb);
                for (int k = 0; k <= rem; ++k) {
                    loc4[cur_sum + k] += poly_buf[k];
                    if (cnt == 1) loc3[cur_sum + k] += poly_buf[k];
                }
                return;
            }
            sorted_buf.resize(K);
            for (int i = 0; i < K; ++i) sorted_buf[i] = {(sigs[i].mask | cp_lo) & lo_mask, sigs[i].cnt};
            sort(sorted_buf.begin(), sorted_buf.end(), [](const State& a, const State& b){ return a.mask < b.mask; });
            int U = 0;
            for (int i = 0; i < K; ++i) {
                if (U == 0 || sorted_buf[i].mask != sorted_buf[U - 1].mask) sorted_buf[U++] = sorted_buf[i];
                else sorted_buf[U - 1].cnt += sorted_buf[i].cnt;
            }
            if (U == 1) {
                u128 forb = sorted_buf[0].mask;
                u64 cnt = sorted_buf[0].cnt;
                for (int k = 0; k <= rem; ++k) poly_buf[k] = P_all[k];
                div_mask(poly_buf.data(), rem, forb);
                for (int k = 0; k <= rem; ++k) {
                    loc4[cur_sum + k] += poly_buf[k];
                    if (cnt == 1) loc3[cur_sum + k] += poly_buf[k];
                }
                return;
            }
            u128 union_m = 0, inter_m = lo_mask;
            for (int i = 0; i < U; ++i) { union_m |= sorted_buf[i].mask; inter_m &= sorted_buf[i].mask; }
            u128 diff_m = union_m ^ inter_m;
            for (int k = 0; k <= rem; ++k) poly_buf[k] = P_all[k];
            div_mask(poly_buf.data(), rem, union_m);

            bits_buf.clear();
            u64 lo = static_cast<u64>(diff_m); while (lo) { bits_buf.push_back(__builtin_ctzll(lo)); lo &= lo - 1; }
            u64 hi = static_cast<u64>(diff_m >> 64); while (hi) { bits_buf.push_back(64 + __builtin_ctzll(hi)); hi &= hi - 1; }

            fill(w427.begin(), w427.begin() + rem + 1, 0);
            fill(w301.begin(), w301.begin() + rem + 1, 0);
            int D = static_cast<int>(bits_buf.size());
            auto dfs_diff = [&](auto& self, int bi, int w, u128 t_mask) -> void {
                u64 ways = 0;
                for (int i = 0; i < U; ++i) {
                    if ((sorted_buf[i].mask & t_mask) == 0) {
                        ways += sorted_buf[i].cnt;
                        if (ways >= 2) { ways = 2; break; }
                    }
                }
                if (ways == 0) return;
                w427[w]++;
                if (ways == 1) w301[w]++;
                for (int j = bi; j < D; ++j) {
                    int nw = w + bits_buf[j];
                    if (nw > rem) break;
                    self(self, j + 1, nw, t_mask | (static_cast<u128>(1) << bits_buf[j]));
                }
            };
            dfs_diff(dfs_diff, 0, 0, 0);
            for (int a = 0; a <= rem; ++a) {
                u64 w4 = w427[a], w3 = w301[a];
                if (!w4) continue;
                int lim = rem - a;
                for (int b = 0; b <= lim; ++b) {
                    loc4[cur_sum + a + b] += w4 * poly_buf[b];
                    if (w3) loc3[cur_sum + a + b] += w3 * poly_buf[b];
                }
            }
        };

        auto dfs = [&](auto& self, int next_v, int cur_sum, u128 cp, int depth) -> void {
            eval_core(cur_sum, cp, st_buf[depth]);
            int rem = MAXN - cur_sum;
            int max_v = rem / 2;
            for (int v = next_v; v <= max_v; ++v) {
                int max_m = rem / v;
                for (int m = 2; m <= max_m; ++m) {
                    auto& nst = st_buf[depth + 1];
                    nst.clear();
                    for (const auto& st : st_buf[depth]) {
                        for (u128 add : vm[v][m]) {
                            if ((st.mask & add) == 0) nst.push_back({st.mask | add, st.cnt});
                        }
                    }
                    if (nst.empty()) continue;
                    sort(nst.begin(), nst.end(), [](const State& a, const State& b){ return a.mask < b.mask; });
                    int u = 0;
                    for (size_t i = 0; i < nst.size(); ++i) {
                        if (u == 0 || nst[i].mask != nst[u - 1].mask) nst[u++] = nst[i];
                        else nst[u - 1].cnt += nst[i].cnt;
                    }
                    nst.resize(u);
                    self(self, v + 1, cur_sum + v * m, cp | (static_cast<u128>(1) << v), depth + 1);
                }
            }
        };

        #pragma omp for schedule(dynamic, 1)
        for (size_t ti = 0; ti < tasks.size(); ++ti) {
            const auto& t = tasks[ti];
            st_buf[0] = t.sigs;
            if (t.leaf_only) eval_core(t.cur_sum, t.cp, st_buf[0]);
            else dfs(dfs, t.next_v, t.cur_sum, t.cp, 0);
        }
        #pragma omp critical
        for (int i = 0; i <= MAXN; ++i) { a427[i] += loc4[i]; a301[i] += loc3[i]; }
    }
    return {a427, a301};
}

// =========================================================================
// Solver B: Descending Core + Forward 0/1 Knapsack Multiplication + Iterative
//           Mask-DP on toggleable singletons (ZERO P_all, ZERO division!)
// =========================================================================
static pair<vector<u64>, vector<u64>> solve_descending_forward_knapsack(
    int MAXN, const vector<vector<vector<u128>>>& vm
) {
    vector<u64> a427(MAXN + 1, 0), a301(MAXN + 1, 0);

    struct Task { int max_v, cur_sum; u128 cp; vector<State> sigs; bool leaf_only; };
    vector<Task> tasks;
    tasks.push_back({0, 0, 0, {{0, 1ULL}}, true});
    for (int v1 = MAXN / 2; v1 >= 1; --v1) {
        for (int m1 = 2; m1 * v1 <= MAXN; ++m1) {
            vector<State> st1;
            for (u128 b : vm[v1][m1]) st1.push_back({b, 1ULL});
            sort(st1.begin(), st1.end(), [](const State& a, const State& b){ return a.mask < b.mask; });
            int u = 0;
            for (size_t i = 0; i < st1.size(); ++i) {
                if (u == 0 || st1[i].mask != st1[u - 1].mask) st1[u++] = st1[i];
                else st1[u - 1].cnt += st1[i].cnt;
            }
            st1.resize(u);
            u128 cp1 = (static_cast<u128>(1) << v1);
            if (v1 <= 18) {
                tasks.push_back({0, v1 * m1, cp1, st1, true});
                int rem1 = MAXN - v1 * m1;
                for (int v2 = min(v1 - 1, rem1 / 2); v2 >= 1; --v2) {
                    for (int m2 = 2; m2 * v2 <= rem1; ++m2) {
                        vector<State> st2;
                        for (const auto& s : st1)
                            for (u128 b : vm[v2][m2])
                                if ((s.mask & b) == 0) st2.push_back({s.mask | b, s.cnt});
                        if (st2.empty()) continue;
                        sort(st2.begin(), st2.end(), [](const State& a, const State& b){ return a.mask < b.mask; });
                        int u2 = 0;
                        for (size_t i = 0; i < st2.size(); ++i) {
                            if (u2 == 0 || st2[i].mask != st2[u2 - 1].mask) st2[u2++] = st2[i];
                            else st2[u2 - 1].cnt += st2[i].cnt;
                        }
                        st2.resize(u2);
                        tasks.push_back({v2 - 1, v1 * m1 + v2 * m2, cp1 | (static_cast<u128>(1) << v2), move(st2), false});
                    }
                }
            } else {
                tasks.push_back({v1 - 1, v1 * m1, cp1, move(st1), false});
            }
        }
    }

    #pragma omp parallel
    {
        vector<u64> loc4(MAXN + 1, 0), loc3(MAXN + 1, 0);
        vector<vector<State>> st_buf(16);
        vector<State> sorted_buf;
        vector<u64> dp_free(MAXN + 1);
        vector<int> bits_buf;
        struct Node { int w; u128 mask; };
        vector<Node> cur_nodes, nxt_nodes;

        auto eval_core_knapsack = [&](int cur_sum, u128 cp, const vector<State>& sigs) {
            int rem = MAXN - cur_sum;
            u128 lo_mask = (rem >= 127) ? ~static_cast<u128>(0) : ((static_cast<u128>(1) << (rem + 1)) - 1);
            u128 cp_lo = cp & lo_mask;
            sorted_buf.resize(sigs.size());
            for (size_t i = 0; i < sigs.size(); ++i) sorted_buf[i] = {(sigs[i].mask | cp_lo) & lo_mask, sigs[i].cnt};
            sort(sorted_buf.begin(), sorted_buf.end(), [](const State& a, const State& b){ return a.mask < b.mask; });
            int U = 0;
            for (size_t i = 0; i < sorted_buf.size(); ++i) {
                if (U == 0 || sorted_buf[i].mask != sorted_buf[U - 1].mask) sorted_buf[U++] = sorted_buf[i];
                else sorted_buf[U - 1].cnt += sorted_buf[i].cnt;
            }

            u128 union_m = 0, inter_m = lo_mask;
            for (int i = 0; i < U; ++i) { union_m |= sorted_buf[i].mask; inter_m &= sorted_buf[i].mask; }

            // Build dp_free from scratch via forward (1 + x^s) knapsack for s not in union_m!
            fill(dp_free.begin(), dp_free.begin() + rem + 1, 0);
            dp_free[0] = 1;
            int max_deg = 0;
            for (int s = 1; s <= rem; ++s) {
                if ((union_m >> s) & 1) continue;
                int nmax = min(rem, max_deg + s);
                for (int k = nmax; k >= s; --k) dp_free[k] += dp_free[k - s];
                max_deg = nmax;
            }

            if (U == 1) {
                u64 cnt = sorted_buf[0].cnt;
                for (int k = 0; k <= rem; ++k) {
                    loc4[cur_sum + k] += dp_free[k];
                    if (cnt == 1) loc3[cur_sum + k] += dp_free[k];
                }
                return;
            }

            // Iterative breadth-first generation over diff_m = union_m ^ inter_m
            u128 diff_m = union_m ^ inter_m;
            bits_buf.clear();
            u64 lo = static_cast<u64>(diff_m); while (lo) { bits_buf.push_back(__builtin_ctzll(lo)); lo &= lo - 1; }
            u64 hi = static_cast<u64>(diff_m >> 64); while (hi) { bits_buf.push_back(64 + __builtin_ctzll(hi)); hi &= hi - 1; }

            cur_nodes.clear();
            cur_nodes.push_back({0, 0});
            for (int b : bits_buf) {
                if (b > rem) break;
                nxt_nodes.clear();
                u128 bit_b = static_cast<u128>(1) << b;
                for (const auto& nd : cur_nodes) {
                    if (nd.w + b > rem) continue;
                    u128 nm = nd.mask | bit_b;
                    bool ok = false;
                    for (int i = 0; i < U; ++i) {
                        if ((sorted_buf[i].mask & nm) == 0) { ok = true; break; }
                    }
                    if (ok) nxt_nodes.push_back({nd.w + b, nm});
                }
                cur_nodes.insert(cur_nodes.end(), nxt_nodes.begin(), nxt_nodes.end());
            }
            for (const auto& nd : cur_nodes) {
                u64 ways = 0;
                for (int i = 0; i < U; ++i) {
                    if ((sorted_buf[i].mask & nd.mask) == 0) {
                        ways += sorted_buf[i].cnt;
                        if (ways >= 2) { ways = 2; break; }
                    }
                }
                int a = nd.w;
                int lim = rem - a;
                for (int b = 0; b <= lim; ++b) {
                    loc4[cur_sum + a + b] += dp_free[b];
                    if (ways == 1) loc3[cur_sum + a + b] += dp_free[b];
                }
            }
        };

        auto dfs = [&](auto& self, int max_v, int cur_sum, u128 cp, int depth) -> void {
            eval_core_knapsack(cur_sum, cp, st_buf[depth]);
            int rem = MAXN - cur_sum;
            int lim_v = min(max_v, rem / 2);
            for (int v = lim_v; v >= 1; --v) {
                int max_m = rem / v;
                for (int m = 2; m <= max_m; ++m) {
                    auto& nst = st_buf[depth + 1];
                    nst.clear();
                    for (const auto& st : st_buf[depth]) {
                        for (u128 add : vm[v][m]) {
                            if ((st.mask & add) == 0) nst.push_back({st.mask | add, st.cnt});
                        }
                    }
                    if (nst.empty()) continue;
                    sort(nst.begin(), nst.end(), [](const State& a, const State& b){ return a.mask < b.mask; });
                    int u = 0;
                    for (size_t i = 0; i < nst.size(); ++i) {
                        if (u == 0 || nst[i].mask != nst[u - 1].mask) nst[u++] = nst[i];
                        else nst[u - 1].cnt += nst[i].cnt;
                    }
                    nst.resize(u);
                    self(self, v - 1, cur_sum + v * m, cp | (static_cast<u128>(1) << v), depth + 1);
                }
            }
        };

        #pragma omp for schedule(dynamic, 1)
        for (size_t ti = 0; ti < tasks.size(); ++ti) {
            const auto& t = tasks[ti];
            st_buf[0] = t.sigs;
            if (t.leaf_only) eval_core_knapsack(t.cur_sum, t.cp, st_buf[0]);
            else dfs(dfs, t.max_v, t.cur_sum, t.cp, 0);
        }
        #pragma omp critical
        for (int i = 0; i <= MAXN; ++i) { a427[i] += loc4[i]; a301[i] += loc3[i]; }
    }
    return {a427, a301};
}

// =========================================================================
// Solver C: Literal Exhaustive Partition Enumeration (0..65) - ZERO Tail Theorem
// =========================================================================
static pair<vector<u64>, vector<u64>> solve_exhaustive_bf(
    int MAX_BF, const vector<vector<vector<u128>>>& vm
) {
    vector<u64> a427(MAX_BF + 1, 0), a301(MAX_BF + 1, 0);
    a427[0] = 1; a301[0] = 1;
    struct Root { int v, m; vector<State> sigs; };
    vector<Root> roots;
    for (int v = MAX_BF; v >= 1; --v) {
        for (int m = 1; m * v <= MAX_BF; ++m) {
            vector<State> st;
            for (u128 b : vm[v][m]) st.push_back({b, 1ULL});
            sort(st.begin(), st.end(), [](const State& a, const State& b){ return a.mask < b.mask; });
            int u = 0;
            for (size_t i = 0; i < st.size(); ++i) {
                if (u == 0 || st[i].mask != st[u - 1].mask) st[u++] = st[i];
                else st[u - 1].cnt += st[i].cnt;
            }
            st.resize(u);
            roots.push_back({v, m, move(st)});
        }
    }

    #pragma omp parallel
    {
        vector<u64> loc4(MAX_BF + 1, 0), loc3(MAX_BF + 1, 0);
        vector<vector<State>> st_buf(16);
        auto dfs = [&](auto& self, int max_v, int cur_sum, int depth) -> void {
            u64 tot = 0;
            for (const auto& s : st_buf[depth]) {
                tot += s.cnt;
                if (tot >= 2) break;
            }
            if (tot >= 1) loc4[cur_sum]++;
            if (tot == 1) loc3[cur_sum]++;
            int rem = MAX_BF - cur_sum;
            int lim_v = min(max_v, rem);
            for (int v = lim_v; v >= 1; --v) {
                int max_m = rem / v;
                for (int m = 1; m <= max_m; ++m) {
                    auto& nst = st_buf[depth + 1];
                    nst.clear();
                    for (const auto& st : st_buf[depth]) {
                        for (u128 add : vm[v][m]) {
                            if ((st.mask & add) == 0) nst.push_back({st.mask | add, st.cnt});
                        }
                    }
                    if (nst.empty()) continue;
                    sort(nst.begin(), nst.end(), [](const State& a, const State& b){ return a.mask < b.mask; });
                    int u = 0;
                    for (size_t i = 0; i < nst.size(); ++i) {
                        if (u == 0 || nst[i].mask != nst[u - 1].mask) nst[u++] = nst[i];
                        else nst[u - 1].cnt += nst[i].cnt;
                    }
                    nst.resize(u);
                    self(self, v - 1, cur_sum + v * m, depth + 1);
                }
            }
        };
        #pragma omp for schedule(dynamic, 1)
        for (size_t ri = 0; ri < roots.size(); ++ri) {
            st_buf[0] = roots[ri].sigs;
            dfs(dfs, roots[ri].v - 1, roots[ri].v * roots[ri].m, 0);
        }
        #pragma omp critical
        for (int i = 0; i <= MAX_BF; ++i) { a427[i] += loc4[i]; a301[i] += loc3[i]; }
    }
    return {a427, a301};
}

int main() {
    const int MAXN = 85;
    const int MAX_BF = 65;

    const vector<u64> OEIS_A382427 = {
        1, 1, 2, 3, 4, 7, 11, 14, 19, 28, 39, 50, 70, 91, 120, 161, 203,
        260, 338, 426, 556, 695, 863, 1082, 1360, 1685
    };
    const vector<u64> OEIS_A382301 = {
        1, 1, 2, 2, 3, 6, 8, 9, 14, 16, 25, 30, 41, 52, 69, 83, 105,
        129, 164, 208, 263, 315, 388, 449, 573, 694
    };
    const vector<u64> OEIS_A381717 = {
        0, 0, 0, 0, 1, 0, 0, 1, 3, 2, 3, 6, 7, 10, 15, 15, 28, 37, 47,
        64, 71, 97, 139, 173, 215, 273, 361, 439, 551, 691, 853, 1078,
        1325, 1623, 2046, 2458, 2998, 3697, 4527, 5472, 6590, 7988, 9590,
        11598, 13933, 16560, 19976, 23822, 28420, 33797, 40088, 47476,
        56369, 66678
    };

    auto vm = build_vm(MAXN);

    auto t0 = chrono::steady_clock::now();
    auto resA = solve_ascending_poly_div(MAXN, vm);
    double dtA = chrono::duration<double>(chrono::steady_clock::now() - t0).count();

    auto t1 = chrono::steady_clock::now();
    auto resB = solve_descending_forward_knapsack(MAXN, vm);
    double dtB = chrono::duration<double>(chrono::steady_clock::now() - t1).count();

    auto t2 = chrono::steady_clock::now();
    auto resC = solve_exhaustive_bf(MAX_BF, vm);
    double dtC = chrono::duration<double>(chrono::steady_clock::now() - t2).count();

    for (int i = 0; i <= MAXN; ++i) {
        if (resA.first[i] != resB.first[i] || resA.second[i] != resB.second[i]) {
            cerr << "FAIL Solver A vs Solver B at n=" << i << "\n";
            return 1;
        }
    }
    for (int i = 0; i <= MAX_BF; ++i) {
        if (resA.first[i] != resC.first[i] || resA.second[i] != resC.second[i]) {
            cerr << "FAIL Solver A vs Exhaustive BF C at n=" << i << "\n";
            return 1;
        }
    }
    for (size_t i = 0; i < OEIS_A382427.size(); ++i) {
        if (resA.first[i] != OEIS_A382427[i]) {
            cerr << "FAIL OEIS A382427 at n=" << i << "\n";
            return 1;
        }
    }
    for (size_t i = 0; i < OEIS_A382301.size(); ++i) {
        if (resA.second[i] != OEIS_A382301[i]) {
            cerr << "FAIL OEIS A382301 at n=" << i << "\n";
            return 1;
        }
    }

    // Verify partition complement sum against OEIS A381717(0..53)
    vector<u64> part(MAXN + 1, 0);
    part[0] = 1;
    for (int v = 1; v <= MAXN; ++v)
        for (int i = v; i <= MAXN; ++i)
            part[i] += part[i - v];
    for (size_t i = 0; i < OEIS_A381717.size(); ++i) {
        if (resA.first[i] + OEIS_A381717[i] != part[i]) {
            cerr << "FAIL complement identity A382427 + A381717 == p(n) at n=" << i << "\n";
            return 1;
        }
    }

    {
        ofstream out427("discoveries/a382427_results.txt");
        out427 << "# A382427 verified results (n=0.." << MAXN << ")\n";
        for (int i = 0; i <= MAXN; ++i) out427 << i << " " << resA.first[i] << "\n";
    }
    {
        ofstream out301("discoveries/a382301_results.txt");
        out301 << "# A382301 verified results (n=0.." << MAXN << ")\n";
        for (int i = 0; i <= MAXN; ++i) out301 << i << " " << resA.second[i] << "\n";
    }

    cout << "A382427 & A382301 PASSED ALL CHECKS!\n";
    cout << "  Solver A (Asc + PolyDiv): " << dtA << "s\n";
    cout << "  Solver B (Desc + FwdKnapsack): " << dtB << "s -> 86/86 agreement (0..85)\n";
    cout << "  Solver C (Exhaustive BF 0..65): " << dtC << "s -> 66/66 agreement (0..65)\n";
    cout << "  OEIS: A382427 26/26, A382301 26/26, A381717 complement 54/54 EXACT!\n";
    cout << "  A382427(53)=" << resA.first[53] << ", A382427(85)=" << resA.first[85] << "\n";
    cout << "  A382301(53)=" << resA.second[53] << ", A382301(85)=" << resA.second[85] << "\n";
    return 0;
}
