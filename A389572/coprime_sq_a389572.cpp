#include <iostream>
#include <vector>
#include <numeric>
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <cassert>

using namespace std;

static inline int popcnt128(__uint128_t x) {
    return __builtin_popcountll((uint64_t)x) + __builtin_popcountll((uint64_t)(x >> 64));
}
static inline int ctz128(__uint128_t x) {
    uint64_t lo = (uint64_t)x;
    return lo ? __builtin_ctzll(lo) : 64 + __builtin_ctzll((uint64_t)(x >> 64));
}

// Solver A: Degree-0/1 peeling + greedy clique-cover bound + highest-degree branching
struct SolverA {
    int n, best;
    __uint128_t best_mask;
    vector<__uint128_t> adj;

    void dfs(__uint128_t rem, int sz, __uint128_t cur_mask) {
        if (sz + popcnt128(rem) <= best) return;

        bool changed = true;
        while (changed) {
            changed = false;
            __uint128_t tmp = rem;
            while (tmp) {
                int u = ctz128(tmp);
                __uint128_t bu = ((__uint128_t)1 << u);
                tmp ^= bu;
                if (!(rem & bu)) continue;
                __uint128_t nb = adj[u] & rem;
                int d = popcnt128(nb);
                if (d == 0) {
                    rem ^= bu;
                    cur_mask |= bu;
                    sz++;
                    changed = true;
                } else if (d == 1) {
                    rem ^= (bu | nb);
                    cur_mask |= bu;
                    sz++;
                    changed = true;
                }
            }
        }

        if (sz + popcnt128(rem) <= best) return;
        if (!rem) {
            best = sz;
            best_mask = cur_mask;
            return;
        }

        int clique_bound = 0;
        __uint128_t uncov = rem;
        while (uncov) {
            int u = ctz128(uncov);
            __uint128_t clique = ((__uint128_t)1 << u);
            __uint128_t cand = uncov & adj[u];
            while (cand) {
                int v = ctz128(cand);
                __uint128_t bv = ((__uint128_t)1 << v);
                cand ^= bv;
                if ((adj[v] & clique) == clique) {
                    clique |= bv;
                    cand &= adj[v];
                }
            }
            uncov ^= clique;
            clique_bound++;
            if (sz + clique_bound > best) break;
        }
        if (!uncov && sz + clique_bound <= best) return;

        int best_u = -1, best_d = -1;
        __uint128_t tmp = rem;
        while (tmp) {
            int u = ctz128(tmp);
            __uint128_t bu = ((__uint128_t)1 << u);
            int d = popcnt128(adj[u] & rem);
            if (d > best_d) { best_d = d; best_u = u; }
            tmp ^= bu;
        }

        __uint128_t bu = ((__uint128_t)1 << best_u);
        dfs(rem & ~(adj[best_u] | bu), sz + 1, cur_mask | bu);
        dfs(rem ^ bu, sz, cur_mask);
    }

    pair<int, vector<int>> solve(const vector<int>& verts, const vector<vector<uint8_t>>& conf) {
        n = verts.size();
        vector<int> vis(n, 0), wit;
        int tot = 0;
        for (int s = 0; s < n; ++s) {
            if (vis[s]) continue;
            vector<int> comp;
            vector<int> q = {s};
            vis[s] = 1;
            for (size_t qi = 0; qi < q.size(); ++qi) {
                int u = q[qi];
                comp.push_back(u);
                for (int v = 0; v < n; ++v) {
                    if (!vis[v] && conf[verts[u]][verts[v]]) {
                        vis[v] = 1;
                        q.push_back(v);
                    }
                }
            }
            int k = comp.size();
            if (k <= 2) {
                tot += 1;
                wit.push_back(verts[comp[0]]);
                continue;
            }
            assert(k <= 128);
            adj.assign(k, 0);
            for (int i = 0; i < k; ++i)
                for (int j = i + 1; j < k; ++j)
                    if (conf[verts[comp[i]]][verts[comp[j]]]) {
                        adj[i] |= ((__uint128_t)1 << j);
                        adj[j] |= ((__uint128_t)1 << i);
                    }
            best = 0;
            best_mask = 0;
            __uint128_t all_m = (k == 128) ? ~(__uint128_t)0 : (((__uint128_t)1 << k) - 1);
            dfs(all_m, 0, 0);
            tot += best;
            for (int i = 0; i < k; ++i)
                if ((best_mask >> i) & 1) wit.push_back(verts[comp[i]]);
        }
        return {tot, wit};
    }
};

// Independent Solver B: Pure lowest-index / Bron-Kerbosch branching without clique bound or degree-1 peeling
struct SolverB {
    int best;
    vector<__uint128_t> adj;
    void dfs(__uint128_t rem, int sz) {
        int rc = popcnt128(rem);
        if (sz + rc <= best) return;
        if (!rem) { best = sz; return; }
        int u = ctz128(rem);
        __uint128_t bu = ((__uint128_t)1 << u);
        dfs(rem & ~(adj[u] | bu), sz + 1);
        dfs(rem ^ bu, sz);
    }
    int solve_per_comp(const vector<int>& verts, const vector<vector<uint8_t>>& conf) {
        int nv = verts.size();
        vector<int> vis(nv, 0);
        int tot = 0;
        for (int s = 0; s < nv; ++s) {
            if (vis[s]) continue;
            vector<int> comp, q = {s};
            vis[s] = 1;
            for (size_t qi = 0; qi < q.size(); ++qi) {
                int u = q[qi];
                comp.push_back(u);
                for (int v = 0; v < nv; ++v) {
                    if (!vis[v] && conf[verts[u]][verts[v]]) {
                        vis[v] = 1;
                        q.push_back(v);
                    }
                }
            }
            int k = comp.size();
            if (k <= 2) { tot += 1; continue; }
            assert(k <= 128);
            adj.assign(k, 0);
            for (int i = 0; i < k; ++i)
                for (int j = i + 1; j < k; ++j)
                    if (conf[verts[comp[i]]][verts[comp[j]]]) {
                        adj[i] |= ((__uint128_t)1 << j);
                        adj[j] |= ((__uint128_t)1 << i);
                    }
            best = 0;
            __uint128_t all_m = (k == 128) ? ~(__uint128_t)0 : (((__uint128_t)1 << k) - 1);
            dfs(all_m, 0);
            tot += best;
        }
        return tot;
    }
};

int main(int argc, char** argv) {
    int M_MAX = (argc > 1) ? stoi(argv[1]) : 314;
    double budget = (argc > 2) ? stod(argv[2]) : 35.0;

    vector<uint64_t> vals(M_MAX + 1);
    for (int x = 1; x <= M_MAX; ++x) vals[x] = (uint64_t)x * x + 1ULL;

    vector<vector<uint8_t>> conf(M_MAX + 1, vector<uint8_t>(M_MAX + 1, 0));
    for (int x = 1; x <= M_MAX; ++x)
        for (int y = x + 1; y <= M_MAX; ++y)
            if (std::gcd(vals[x], vals[y]) > 1)
                conf[x][y] = conf[y][x] = 1;

    auto verify_witness = [&](const vector<int>& wit) {
        for (size_t i = 0; i < wit.size(); ++i)
            for (size_t j = i + 1; j < wit.size(); ++j)
                assert(std::gcd(vals[wit[i]], vals[wit[j]]) == 1);
    };

    SolverA sa;
    SolverB sb;
    ofstream fout("discoveries/a389572_results.txt");
    ofstream fwit("discoveries/a389572_witnesses.txt");

    auto t0 = chrono::steady_clock::now();
    int cur_max_n = 0;
    int prev_even_alpha = 0;
    vector<int> prev_even_wit;

    for (int M = 1; M <= M_MAX; ++M) {
        int best_alpha = prev_even_alpha;
        vector<int> best_wit = prev_even_wit;

        if (M % 2 == 0) {
            vector<int> evens;
            for (int x = 2; x <= M; x += 2) evens.push_back(x);
            auto [ea, ewit] = sa.solve(evens, conf);
            verify_witness(ewit);
            assert((int)ewit.size() == ea);
            assert(ea == sb.solve_per_comp(evens, conf));
            prev_even_alpha = ea;
            prev_even_wit = ewit;
            if (ea > best_alpha) {
                best_alpha = ea;
                best_wit = ewit;
            }
        }

        // Check EVERY odd <= M!
        for (int odd = 1; odd <= M; odd += 2) {
            vector<int> allowed;
            for (int x = 2; x <= M; x += 2)
                if (!conf[odd][x]) allowed.push_back(x);
            if ((int)allowed.size() + 1 <= best_alpha) continue;
            auto [oa, owit] = sa.solve(allowed, conf);
            if (oa + 1 > best_alpha) {
                assert(oa == sb.solve_per_comp(allowed, conf));
                best_alpha = oa + 1;
                best_wit = owit;
                best_wit.push_back(odd);
                verify_witness(best_wit);
            }
        }

        while (cur_max_n < best_alpha) {
            cur_max_n++;
            sort(best_wit.begin(), best_wit.end());
            fout << cur_max_n << " " << M << "\n";
            fout.flush();
            fwit << cur_max_n << " " << M;
            for (int v : best_wit) fwit << " " << v;
            fwit << "\n";
            fwit.flush();
            double tot = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
            cout << "A389572(" << cur_max_n << ") = " << M << "  total=" << tot << "s" << endl;
        }
        double tot = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
        if (tot > budget) {
            cout << "Time budget reached cleanly at M=" << M << " (max_n=" << cur_max_n << ")" << endl;
            break;
        }
    }
    return 0;
}
