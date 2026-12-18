#include <algorithm>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>

using namespace std;
using u64 = uint64_t;

static const vector<u64> OEIS_A318403 = {
    1, 1, 1, 2, 2, 3, 4, 6, 8, 12,
    13, 22, 31
};

// ============================================================================
// Solver A: Weight-Sorted Antichain DFS + Component Minimum-Element Lower Bound
// Generates strict antichains of non-empty finite subsets (bitmasks in uint64_t)
// sorted by (weight, mask) ascending. Whenever k >= 2 sets split into c >= 2
// vertex-disjoint components U_0..U_{c-1}, any future set(s) bridging them must
// touch at least one vertex in each disjoint U_a, costing weight >= sum min(U_a).
// ============================================================================
struct SubW {
    int w;
    u64 m;
};

static vector<u64> solve_A(int N) {
    assert(N <= 63);
    vector<SubW> subs;
    auto gen_sub = [&](auto& self, int start, int cur_sum, u64 mask) -> void {
        if (mask) subs.push_back({cur_sum, mask});
        for (int x = start; x <= N - cur_sum; ++x) {
            self(self, x + 1, cur_sum + x, mask | (1ULL << x));
        }
    };
    gen_sub(gen_sub, 1, 0, 0);
    sort(subs.begin(), subs.end(), [](const SubW& a, const SubW& b) {
        if (a.w != b.w) return a.w < b.w;
        return a.m < b.m;
    });
    int M = subs.size();

    vector<u64> res(N + 1, 0);
    res[0] = 1;
    u64 masks[64];
    int k = 0;

    auto dfs = [&](auto& self, int start_idx, int cur_sum) -> void {
        int rem = N - cur_sum;
        if (k == 1) {
            res[cur_sum]++;
        } else if (k >= 2) {
            u64 comp_union[64];
            int comp_cnt = 0;
            u64 vis = 0;
            for (int s = 0; s < k; ++s) {
                if (vis & (1ULL << s)) continue;
                u64 u_union = 0;
                int q[64], qh = 0, qt = 0;
                vis |= (1ULL << s);
                q[qt++] = s;
                while (qh < qt) {
                    int u = q[qh++];
                    u64 mu = masks[u];
                    u_union |= mu;
                    for (int w = 0; w < k; ++w) {
                        if (!(vis & (1ULL << w)) && (mu & masks[w])) {
                            vis |= (1ULL << w);
                            q[qt++] = w;
                        }
                    }
                }
                comp_union[comp_cnt++] = u_union;
            }
            if (comp_cnt == 1) {
                res[cur_sum]++;
            } else {
                int lb = 0;
                for (int c = 0; c < comp_cnt; ++c) lb += __builtin_ctzll(comp_union[c]);
                if (lb > rem) return;
            }
        }
        for (int j = start_idx; j < M; ++j) {
            int wj = subs[j].w;
            if (wj > rem) break;
            u64 mj = subs[j].m;
            bool bad = false;
            for (int i = 0; i < k; ++i) {
                if ((masks[i] & mj) == masks[i]) { bad = true; break; }
            }
            if (!bad) {
                masks[k++] = mj;
                self(self, j + 1, cur_sum + wj);
                k--;
            }
        }
    };
    dfs(dfs, 0, 0);
    return res;
}

// ============================================================================
// Solver B: Minimum-Element-Bucketed DFS + Union-Find + Dead-Component Pruning
// Independent subset ordering: (min_elem ASC, weight ASC, mask ASC) with O(1)
// bucket jumps over oversized weights, Union-Find connectivity, and exact
// dead-component check: any component U whose bits satisfy (U >> cur_min_e) == 0
// cannot overlap ANY remaining subset in the DFS subtree.
// ============================================================================
struct SubE {
    int min_e, w;
    u64 m;
};

static vector<u64> solve_B(int N) {
    assert(N <= 63);
    vector<SubE> subs;
    auto gen_sub = [&](auto& self, int start, int cur_sum, u64 mask) -> void {
        if (mask) subs.push_back({__builtin_ctzll(mask), cur_sum, mask});
        for (int x = start; x <= N - cur_sum; ++x) {
            self(self, x + 1, cur_sum + x, mask | (1ULL << x));
        }
    };
    gen_sub(gen_sub, 1, 0, 0);
    sort(subs.begin(), subs.end(), [](const SubE& a, const SubE& b) {
        if (a.min_e != b.min_e) return a.min_e < b.min_e;
        if (a.w != b.w) return a.w < b.w;
        return a.m < b.m;
    });
    int M = subs.size();
    vector<int> next_bucket(M + 1, M);
    for (int i = M - 1; i >= 0; --i) {
        if (i + 1 < M && subs[i].min_e == subs[i + 1].min_e)
            next_bucket[i] = next_bucket[i + 1];
        else
            next_bucket[i] = i + 1;
    }

    vector<u64> res(N + 1, 0);
    res[0] = 1;
    u64 masks[64];
    int k = 0;

    auto dfs = [&](auto& self, int start_idx, int cur_sum) -> void {
        int rem = N - cur_sum;
        if (k == 1) {
            res[cur_sum]++;
        } else if (k >= 2) {
            int parent[64];
            u64 comp_u[64];
            for (int i = 0; i < k; ++i) { parent[i] = i; comp_u[i] = masks[i]; }
            auto find = [&](int a) {
                while (parent[a] != a) { parent[a] = parent[parent[a]]; a = parent[a]; }
                return a;
            };
            int comps = k;
            for (int i = 0; i < k; ++i) {
                for (int j = i + 1; j < k; ++j) {
                    if (masks[i] & masks[j]) {
                        int ra = find(i), rb = find(j);
                        if (ra != rb) {
                            parent[ra] = rb;
                            comp_u[rb] |= comp_u[ra];
                            comps--;
                        }
                    }
                }
            }
            if (comps == 1) {
                res[cur_sum]++;
            } else {
                if (start_idx >= M) return;
                int cur_min_e = subs[start_idx].min_e;
                int lb = 0;
                for (int i = 0; i < k; ++i) {
                    if (parent[i] == i) {
                        u64 u = comp_u[i];
                        if ((u >> cur_min_e) == 0) return;
                        lb += __builtin_ctzll(u);
                    }
                }
                if (lb > rem) return;
            }
        }
        int j = start_idx;
        while (j < M) {
            if (subs[j].min_e > rem) break;
            if (subs[j].w > rem) {
                j = next_bucket[j];
                continue;
            }
            u64 mj = subs[j].m;
            bool bad = false;
            for (int i = 0; i < k; ++i) {
                if ((masks[i] & mj) == masks[i] || (masks[i] & mj) == mj) { bad = true; break; }
            }
            if (!bad) {
                masks[k++] = mj;
                self(self, j + 1, cur_sum + subs[j].w);
                k--;
            }
            j++;
        }
    };
    dfs(dfs, 0, 0);
    return res;
}

// Exhaustive unpruned brute force (lex mask order, no component LB pruning) on n=0..24
static vector<u64> brute_unpruned(int max_b) {
    vector<SubW> subs;
    auto gen_sub = [&](auto& self, int start, int cur_sum, u64 mask) -> void {
        if (mask) subs.push_back({cur_sum, mask});
        for (int x = start; x <= max_b - cur_sum; ++x)
            self(self, x + 1, cur_sum + x, mask | (1ULL << x));
    };
    gen_sub(gen_sub, 1, 0, 0);
    sort(subs.begin(), subs.end(), [](const SubW& a, const SubW& b) { return a.m < b.m; });
    int M = subs.size();

    vector<u64> res(max_b + 1, 0);
    res[0] = 1;
    u64 masks[64];
    int k = 0;

    auto dfs = [&](auto& self, int start_idx, int cur_sum) -> void {
        if (k == 1) {
            res[cur_sum]++;
        } else if (k >= 2) {
            u64 vis = 1;
            int q[64], qh = 0, qt = 0;
            q[qt++] = 0;
            while (qh < qt) {
                int u = q[qh++];
                for (int w = 0; w < k; ++w) {
                    if (!(vis & (1ULL << w)) && (masks[u] & masks[w])) {
                        vis |= (1ULL << w);
                        q[qt++] = w;
                    }
                }
            }
            if (qt == k) res[cur_sum]++;
        }
        int rem = max_b - cur_sum;
        for (int j = start_idx; j < M; ++j) {
            if (subs[j].w > rem) continue;
            u64 mj = subs[j].m;
            bool bad = false;
            for (int i = 0; i < k; ++i) {
                if ((masks[i] & mj) == masks[i] || (masks[i] & mj) == mj) { bad = true; break; }
            }
            if (!bad) {
                masks[k++] = mj;
                self(self, j + 1, cur_sum + subs[j].w);
                k--;
            }
        }
    };
    dfs(dfs, 0, 0);
    return res;
}

int main() {
    auto t0 = chrono::high_resolution_clock::now();
    const int MAXN = 55;

    auto resA = solve_A(MAXN);
    auto t1 = chrono::high_resolution_clock::now();

    auto resB = solve_B(MAXN);
    auto t2 = chrono::high_resolution_clock::now();

    for (int i = 0; i < (int)OEIS_A318403.size(); ++i) {
        assert(resA[i] == OEIS_A318403[i]);
    }
    cout << "OEIS A318403 exact match: 13/13 OK\n";

    for (int n = 0; n <= MAXN; ++n) {
        assert(resA[n] == resB[n]);
    }
    cout << "Solver A vs Solver B (Min-Elem Bucketed + Union-Find): 56/56 exact agreement!\n";
    cout << "  Solver A time (n=0..55): " << chrono::duration<double>(t1 - t0).count() << "s\n";
    cout << "  Solver B time (n=0..55): " << chrono::duration<double>(t2 - t1).count() << "s\n";

    auto bf = brute_unpruned(24);
    for (int n = 0; n <= 24; ++n) {
        assert(resA[n] == bf[n]);
    }
    cout << "Unpruned Lex-Ordered Exhaustive Brute Force (n=0..24): 25/25 OK\n";

    ofstream out("/home/antigravity/erdos_straus_lab/discoveries/a318403_results.txt");
    out << "# A318403 verified results (n=0.." << MAXN << ")\n";
    for (int n = 0; n <= MAXN; ++n) {
        out << n << " " << resA[n] << "\n";
    }
    out.close();
    cout << "a(12)=" << resA[12] << ", a(30)=" << resA[30] << ", a(55)=" << resA[55] << "\n";
    return 0;
}
