#include <iostream>
#include <vector>
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <cassert>

using namespace std;

using u128 = __uint128_t;

struct SmallSet {
    vector<u128> v;
    bool contains(u128 x) const { return binary_search(v.begin(), v.end(), x); }
    void insert_sorted_unique(const vector<u128>& add) {
        vector<u128> m(v.size() + add.size());
        merge(v.begin(), v.end(), add.begin(), add.end(), m.begin());
        v.swap(m);
    }
};

// Incremental / exact canonical check using packed vector of uint64 block codes
// Notice property is downward-closed (hereditary): if a submultiset cur fails, NO extension of cur can succeed!
static bool is_prodsum_knapsack(const vector<int>& y) {
    int m = y.size();
    assert(m <= 16);
    vector<u128> blk_code(m, 0);
    vector<u128> blk_sum(m, 0);
    int max_b = 0;

    vector<pair<vector<u128>, u128>> pv;
    pv.reserve(512);

    auto dfs = [&](auto& self, int idx, int prev_b) -> void {
        if (idx == m) {
            vector<u128> canon(blk_code.begin(), blk_code.begin() + max_b);
            sort(canon.begin(), canon.end());
            u128 prod = 1;
            for (int b = 0; b < max_b; ++b) prod *= blk_sum[b];
            pv.push_back({move(canon), prod});
            return;
        }
        int x = y[idx];
        bool same = (idx > 0 && y[idx - 1] == x);
        int lo = same ? prev_b : -1;
        if (lo == -1) {
            self(self, idx + 1, -1);
            lo = 0;
        }
        for (int b = lo; b < max_b; ++b) {
            u128 old_c = blk_code[b];
            blk_code[b] = (old_c << 8) | (u128)x;
            blk_sum[b] += (u128)x;
            self(self, idx + 1, b);
            blk_sum[b] -= (u128)x;
            blk_code[b] = old_c;
        }
        int b = max_b;
        blk_code[b] = (u128)x;
        blk_sum[b] = (u128)x;
        max_b++;
        self(self, idx + 1, b);
        max_b--;
    };
    dfs(dfs, 0, -1);

    sort(pv.begin(), pv.end(), [](const auto& a, const auto& b) { return a.first < b.first; });

    vector<u128> uniq_vals;
    uniq_vals.reserve(pv.size());
    for (size_t i = 0; i < pv.size(); ++i) {
        if (i == 0 || pv[i].first != pv[i - 1].first) {
            uniq_vals.push_back(pv[i].second);
        }
    }
    sort(uniq_vals.begin(), uniq_vals.end());
    for (size_t i = 1; i < uniq_vals.size(); ++i) {
        if (uniq_vals[i] == uniq_vals[i - 1]) return false;
    }
    return true;
}

static bool is_prodsum_knapsack_exact_ref(const vector<int>& y) {
    vector<int> ys = y;
    sort(ys.begin(), ys.end());
    int m = ys.size();
    vector<vector<int>> blocks;
    vector<pair<vector<vector<int>>, u128>> pv;

    auto dfs = [&](auto& self, int idx, int max_b) -> void {
        if (idx == m) {
            auto canon = blocks;
            sort(canon.begin(), canon.end());
            u128 prod = 1;
            for (const auto& b : blocks) {
                u128 s = 0;
                for (int v : b) s += (u128)v;
                prod *= s;
            }
            pv.push_back({move(canon), prod});
            return;
        }
        self(self, idx + 1, max_b);
        int x = ys[idx];
        for (int b = 0; b < max_b; ++b) {
            blocks[b].push_back(x);
            self(self, idx + 1, max_b);
            blocks[b].pop_back();
        }
        blocks.push_back({x});
        self(self, idx + 1, max_b + 1);
        blocks.pop_back();
    };
    dfs(dfs, 0, 0);

    sort(pv.begin(), pv.end(), [](const auto& a, const auto& b) { return a.first < b.first; });
    vector<u128> vals;
    for (size_t i = 0; i < pv.size(); ++i) {
        if (i == 0 || pv[i].first != pv[i - 1].first) vals.push_back(pv[i].second);
    }
    sort(vals.begin(), vals.end());
    for (size_t i = 1; i < vals.size(); ++i)
        if (vals[i] == vals[i - 1]) return false;
    return true;
}

// Solver A: Increasing parts with HEREDITARY prodsum pruning at every internal step!
static uint64_t solve_solver_a(int n) {
    if (n == 0) return 1;
    if (n == 1) return 0;
    uint64_t ans = 0;
    vector<int> cur;
    auto dfs_gen = [&](auto& self, int rem, int min_p, const SmallSet& sums, const SmallSet& prods) -> void {
        if (rem == 0) {
            ans++; // already verified by hereditary check on push!
            return;
        }
        for (int p = min_p; p <= rem; ++p) {
            if (p * 2 > rem && p < rem) p = rem;
            if (sums.contains((u128)p) || prods.contains((u128)p)) continue;

            SmallSet cs = sums, cp = prods;
            vector<u128> ls = cs.v, lp = cp.v;
            int c = 1;
            int pushed = 0;
            while (c * p <= rem) {
                vector<u128> nls, nlp;
                bool ok = true;
                for (u128 s : ls) {
                    u128 ns = s + (u128)p;
                    if (cs.contains(ns)) { ok = false; break; }
                    nls.push_back(ns);
                }
                if (!ok) break;
                for (u128 q : lp) {
                    u128 nq = q * (u128)p;
                    if (cp.contains(nq)) { ok = false; break; }
                    nlp.push_back(nq);
                }
                if (!ok) break;
                cs.insert_sorted_unique(nls);
                cp.insert_sorted_unique(nlp);
                ls.swap(nls);
                lp.swap(nlp);
                cur.push_back(p);
                pushed++;
                // HEREDITARY PRUNE: if cur itself already has a product-sum collision, no extension can work!
                if (!is_prodsum_knapsack(cur)) break;
                self(self, rem - c * p, p + 1, cs, cp);
                c++;
            }
            for (int k = 0; k < pushed; ++k) cur.pop_back();
        }
    };
    SmallSet s0, p0;
    s0.v = {0};
    p0.v = {1};
    dfs_gen(dfs_gen, n, 2, s0, p0);
    return ans;
}

// Independent Solver B: Decreasing traversal with hereditary exact_ref check (and NO subset-product filter!)
static uint64_t solve_solver_b(int n) {
    if (n == 0) return 1;
    if (n == 1) return 0;
    uint64_t ans = 0;
    vector<int> cur;
    auto dfs_dec = [&](auto& self, int rem, int max_p, const SmallSet& sums) -> void {
        if (rem == 0) {
            ans++;
            return;
        }
        int lim = min(rem, max_p);
        for (int p = lim; p >= 2; --p) {
            if (sums.contains((u128)p)) continue;
            SmallSet cs = sums;
            vector<u128> ls = cs.v;
            int c = 1;
            int pushed = 0;
            while (c * p <= rem) {
                vector<u128> nls;
                bool ok = true;
                for (u128 s : ls) {
                    u128 ns = s + (u128)p;
                    if (cs.contains(ns)) { ok = false; break; }
                    nls.push_back(ns);
                }
                if (!ok) break;
                cs.insert_sorted_unique(nls);
                ls.swap(nls);
                cur.push_back(p);
                pushed++;
                if (!is_prodsum_knapsack_exact_ref(cur)) break;
                self(self, rem - c * p, p - 1, cs);
                c++;
            }
            for (int k = 0; k < pushed; ++k) cur.pop_back();
        }
    };
    SmallSet s0;
    s0.v = {0};
    dfs_dec(dfs_dec, n, n, s0);
    return ans;
}

// Second independent full-range verifier across ALL n=0..72:
// Decreasing traversal + vector<vector<int>> exact_ref (no u128 blk_code bitpacking!)
static uint64_t solve_solver_b_full(int n) {
    if (n == 0) return 1;
    if (n == 1) return 0;
    uint64_t ans = 0;
    vector<int> cur;
    auto dfs_dec = [&](auto& self, int rem, int max_p, const SmallSet& sums, const SmallSet& prods) -> void {
        if (rem == 0) {
            ans++;
            return;
        }
        int lim = min(rem, max_p);
        for (int p = lim; p >= 2; --p) {
            if (sums.contains((u128)p) || prods.contains((u128)p)) continue;
            SmallSet cs = sums, cp = prods;
            vector<u128> ls = cs.v, lp = cp.v;
            int c = 1;
            int pushed = 0;
            while (c * p <= rem) {
                vector<u128> nls, nlp;
                bool ok = true;
                for (u128 s : ls) {
                    u128 ns = s + (u128)p;
                    if (cs.contains(ns)) { ok = false; break; }
                    nls.push_back(ns);
                }
                if (!ok) break;
                for (u128 q : lp) {
                    u128 nq = q * (u128)p;
                    if (cp.contains(nq)) { ok = false; break; }
                    nlp.push_back(nq);
                }
                if (!ok) break;
                cs.insert_sorted_unique(nls);
                cp.insert_sorted_unique(nlp);
                ls.swap(nls);
                lp.swap(nlp);
                cur.push_back(p);
                pushed++;
                if (!is_prodsum_knapsack_exact_ref(cur)) break;
                self(self, rem - c * p, p - 1, cs, cp);
                c++;
            }
            for (int k = 0; k < pushed; ++k) cur.pop_back();
        }
    };
    SmallSet s0, p0;
    s0.v = {0};
    p0.v = {1};
    dfs_dec(dfs_dec, n, n, s0, p0);
    return ans;
}

int main(int argc, char** argv) {
    int max_n = (argc > 1) ? stoi(argv[1]) : 72;
    double budget = (argc > 2) ? stod(argv[2]) : 45.0;

    ofstream fout("discoveries/a320052_results.txt");
    auto t0 = chrono::steady_clock::now();

    for (int n = 0; n <= max_n; ++n) {
        auto ts = chrono::steady_clock::now();
        uint64_t ans = solve_solver_a(n);
        uint64_t ans_dec = solve_solver_b_full(n);
        assert(ans == ans_dec);
        if (n <= 24) {
            uint64_t ref = solve_solver_b(n);
            assert(ans == ref);
        }
        fout << n << " " << ans << "\n";
        fout.flush();
        double dt = chrono::duration<double>(chrono::steady_clock::now() - ts).count();
        double tot = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
        cout << "A320052(" << n << ") = " << ans << "  dt=" << dt << "s  total=" << tot << "s" << endl;
        if (tot > budget) {
            cout << "Time budget reached cleanly at n=" << n << endl;
            break;
        }
    }
    return 0;
}
