#include <algorithm>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <set>
#include <vector>

using namespace std;

// OEIS A237586 published terms for n = 1..7 (Charles R Greathouse IV / Giovanni Resta, Feb 2014)
static const vector<int> OEIS_A237586 = {1, 4, 11, 23, 43, 71, 103};

static vector<int> get_primes(int lim) {
    vector<int> p;
    for (int x = 2; x <= lim; ++x) {
        bool ok = true;
        for (int q : p) {
            if (q * q > x) break;
            if (x % q == 0) { ok = false; break; }
        }
        if (ok) p.push_back(x);
    }
    return p;
}

// Solver A (Exact Lower Bound):
// Any prime p can divide at most n cells in an n x n grid where every row & column
// is pairwise coprime (otherwise by Pigeonhole/Row-or-Column... wait: at most 1 per row -> <= n!).
// With k primes p_1,...,p_k, at most n*k grid cells are divisible by at least one p_i,
// so at least n^2 - n*k distinct grid values are coprime to p_1 * ... * p_k.
// Because swapping a larger prime q_i for a smaller prime p_i strictly decreases or maintains
// deleted multiples in {1..M}, prefixes of the primes maximize this bound across all k-prime sets.
static pair<int, vector<int>> exact_pigeonhole_lower_bound(int n) {
    if (n == 1) return {1, {}};
    if (n == 2) return {4, {}};
    auto primes = get_primes(n * n * 3 + 100);
    int best = n * n;
    vector<int> best_ps;
    for (int k = 1; k <= (int)primes.size(); ++k) {
        int need = n * n - n * k;
        if (need <= 0) break;
        int cnt = 0, t = 0;
        while (cnt < need) {
            ++t;
            bool cop = true;
            for (int i = 0; i < k; ++i) {
                if (t % primes[i] == 0) { cop = false; break; }
            }
            if (cop) ++cnt;
        }
        if (t > best) {
            best = t;
            best_ps.assign(primes.begin(), primes.begin() + k);
        }
    }
    return {best, best_ps};
}

// Bipartite augmenting-path sampler for extracting mutually disjoint n-transversals.
static vector<vector<pair<int, int>>> pick_disjoint_transversals(int n, int count, mt19937_64& rng) {
    while (true) {
        vector<vector<int>> free_cols(n, vector<int>(n, 1));
        vector<vector<pair<int, int>>> trans;
        bool ok = true;
        for (int t = 0; t < count; ++t) {
            vector<int> rord(n);
            iota(rord.begin(), rord.end(), 0);
            shuffle(rord.begin(), rord.end(), rng);
            vector<int> match_col(n, -1);
            auto dfs = [&](auto& self, int r, vector<int>& vis) -> bool {
                vector<int> cs;
                for (int c = 0; c < n; ++c) if (free_cols[r][c]) cs.push_back(c);
                shuffle(cs.begin(), cs.end(), rng);
                for (int c : cs) {
                    if (vis[c]) continue;
                    vis[c] = 1;
                    if (match_col[c] == -1 || self(self, match_col[c], vis)) {
                        match_col[c] = r;
                        return true;
                    }
                }
                return false;
            };
            for (int r : rord) {
                vector<int> vis(n, 0);
                bool got = false;
                for (int c = 0; c < n; ++c) {
                    if (free_cols[r][c] && match_col[c] == -1) {
                        match_col[c] = r;
                        got = true;
                        break;
                    }
                }
                if (!got && !dfs(dfs, r, vis)) { ok = false; break; }
            }
            if (!ok) break;
            vector<pair<int, int>> tr(n);
            for (int c = 0; c < n; ++c) {
                int r = match_col[c];
                free_cols[r][c] = 0;
                tr[r] = {r, c};
            }
            trans.push_back(std::move(tr));
        }
        if (ok) return trans;
    }
}

static bool audit_grid(int n, int M, const vector<int>& mat) {
    if ((int)mat.size() != n * n) return false;
    set<int> uniq;
    for (int x : mat) {
        if (x < 1 || x > M) return false;
        uniq.insert(x);
    }
    if ((int)uniq.size() != n * n) return false;
    for (int r = 0; r < n; ++r) {
        for (int c1 = 0; c1 < n; ++c1) {
            for (int c2 = c1 + 1; c2 < n; ++c2) {
                if (std::gcd(mat[r * n + c1], mat[r * n + c2]) != 1) return false;
                if (std::gcd(mat[c1 * n + r], mat[c2 * n + r]) != 1) return false;
            }
        }
    }
    return true;
}

// Solver B (Constructive Witness at Exact M = L(n)):
// Places the extremal coprime integers S_cop alongside k balanced multiples of p_1..p_k
// seeded on mutually disjoint Latin transversals (plus heavy near-saturated boundary primes),
// then eliminates all residual prime conflicts via guided WalkSAT / Simulated Annealing.
static bool construct_witness_grid(int n, int M, const vector<int>& ps, uint64_t seed, vector<int>& out_mat) {
    if (n == 1) { out_mat = {1}; return audit_grid(1, 1, out_mat); }
    if (n == 2) { out_mat = {1, 2, 4, 3}; return audit_grid(2, 4, out_mat); }

    int k = (int)ps.size();
    vector<int> s_cop;
    for (int x = 1; x <= M; ++x) {
        bool cop = true;
        for (int p : ps) if (x % p == 0) { cop = false; break; }
        if (cop) s_cop.push_back(x);
    }
    if ((int)s_cop.size() != n * n - n * k) return false;

    auto allp = get_primes(M);
    auto factor_ids = [&](int x) {
        vector<int> res;
        for (int i = 0; i < (int)allp.size(); ++i) {
            int p = allp[i];
            if (p * p > x) break;
            if (x % p == 0) { res.push_back(i); while (x % p == 0) x /= p; }
        }
        if (x > 1) res.push_back((int)(lower_bound(allp.begin(), allp.end(), x) - allp.begin()));
        return res;
    };

    vector<int> freq(allp.size(), 0);
    for (int v : s_cop) for (int pi : factor_ids(v)) freq[pi]++;

    mt19937_64 rng(seed);
    vector<vector<int>> ps_buckets(k);
    for (int p_idx = k - 1; p_idx >= 0; --p_idx) {
        int p = ps[p_idx];
        vector<int> cand;
        for (int x = 2; x <= M; ++x) {
            if (x % p != 0) continue;
            bool bad = false;
            for (int q : ps) if (q != p && x % q == 0) { bad = true; break; }
            if (!bad) cand.push_back(x);
        }
        for (int step = 0; step < n; ++step) {
            int best_x = -1;
            uint64_t best_sc = UINT64_MAX;
            for (int x : cand) {
                if (find(ps_buckets[p_idx].begin(), ps_buckets[p_idx].end(), x) != ps_buckets[p_idx].end()) continue;
                auto fids = factor_ids(x);
                bool ok = true;
                uint64_t sc = rng() % 7;
                for (int fi : fids) {
                    if (allp[fi] == p) continue;
                    if (freq[fi] + 1 > n) { ok = false; break; }
                    uint64_t f = (uint64_t)(freq[fi] + 1);
                    sc += f * f * f * f * 100ULL;
                }
                if (ok && sc < best_sc) { best_sc = sc; best_x = x; }
            }
            if (best_x == -1) return false;
            ps_buckets[p_idx].push_back(best_x);
            for (int fi : factor_ids(best_x)) freq[fi]++;
        }
    }

    vector<int> heavy_pi;
    for (int i = 0; i < (int)allp.size(); ++i) {
        if (allp[i] > ps.back() && freq[i] >= max(2, n - 5)) heavy_pi.push_back(i);
    }
    int k_trans = min(k, max(0, n - 1));
    int hcnt = min((int)heavy_pi.size(), max(0, (n - 1) - k_trans));
    if (hcnt > 6) hcnt = 6;
    vector<vector<pair<int, int>>> trans;
    if (k_trans + hcnt > 0) {
        trans = pick_disjoint_transversals(n, k_trans + hcnt, rng);
    }

    vector<int> all_vals;
    all_vals.reserve(n * n);
    vector<int> grid(n * n, -1);

    for (int i = 0; i < k_trans; ++i) {
        shuffle(ps_buckets[i].begin(), ps_buckets[i].end(), rng);
        for (int r = 0; r < n; ++r) {
            auto [rr, cc] = trans[i][r];
            grid[rr * n + cc] = (int)all_vals.size();
            all_vals.push_back(ps_buckets[i][r]);
        }
    }

    vector<int> remaining_s;
    for (int i = k_trans; i < k; ++i) {
        for (int v : ps_buckets[i]) remaining_s.push_back(v);
    }
    vector<vector<int>> heavy_buckets(hcnt);
    for (int x : s_cop) {
        auto fids = factor_ids(x);
        int assigned = -1;
        for (int hi = 0; hi < hcnt; ++hi) {
            if (find(fids.begin(), fids.end(), heavy_pi[hi]) != fids.end()) {
                if ((int)heavy_buckets[hi].size() < n) { assigned = hi; break; }
            }
        }
        if (assigned != -1) heavy_buckets[assigned].push_back(x);
        else remaining_s.push_back(x);
    }
    for (int hi = 0; hi < hcnt; ++hi) {
        while ((int)heavy_buckets[hi].size() < n && !remaining_s.empty()) {
            heavy_buckets[hi].push_back(remaining_s.back());
            remaining_s.pop_back();
        }
        shuffle(heavy_buckets[hi].begin(), heavy_buckets[hi].end(), rng);
        for (int r = 0; r < n; ++r) {
            auto [rr, cc] = trans[k_trans + hi][r];
            grid[rr * n + cc] = (int)all_vals.size();
            all_vals.push_back(heavy_buckets[hi][r]);
        }
    }
    shuffle(remaining_s.begin(), remaining_s.end(), rng);
    int ridx = 0;
    for (int pos = 0; pos < n * n; ++pos) {
        if (grid[pos] == -1) {
            grid[pos] = (int)all_vals.size();
            all_vals.push_back(remaining_s[ridx++]);
        }
    }

    vector<int> active_p_map(allp.size(), -1);
    int P = 0;
    for (int i = 0; i < (int)allp.size(); ++i) if (freq[i] >= 2) active_p_map[i] = P++;
    vector<int> pw(P, 1);
    for (int i = 0; i < (int)allp.size(); ++i) {
        if (active_p_map[i] != -1) {
            pw[active_p_map[i]] = (i < k) ? 4 : (freq[i] >= n - 4 ? 3 : 1);
        }
    }
    vector<vector<int>> vprimes(n * n);
    for (int idx = 0; idx < n * n; ++idx) {
        for (int fi : factor_ids(all_vals[idx])) {
            if (active_p_map[fi] != -1) vprimes[idx].push_back(active_p_map[fi]);
        }
    }

    vector<vector<int>> row_cnt(n, vector<int>(P, 0));
    vector<vector<int>> col_cnt(n, vector<int>(P, 0));
    long long w_conflicts = 0;
    int raw_conflicts = 0;
    auto add_cell = [&](int pos, int cell_id, int d) {
        int r = pos / n, c = pos % n;
        for (int pid : vprimes[cell_id]) {
            if (d == 1) {
                int add = row_cnt[r][pid] + col_cnt[c][pid];
                raw_conflicts += add;
                w_conflicts += (long long)add * pw[pid];
                row_cnt[r][pid]++; col_cnt[c][pid]++;
            } else {
                row_cnt[r][pid]--; col_cnt[c][pid]--;
                int sub = row_cnt[r][pid] + col_cnt[c][pid];
                raw_conflicts -= sub;
                w_conflicts -= (long long)sub * pw[pid];
            }
        }
    };
    for (int pos = 0; pos < n * n; ++pos) add_cell(pos, grid[pos], 1);

    auto cell_conf = [&](int pos) {
        int r = pos / n, c = pos % n, sc = 0;
        for (int pid : vprimes[grid[pos]]) sc += (row_cnt[r][pid] - 1) + (col_cnt[c][pid] - 1);
        return sc;
    };

    double temp = 0.8;
    for (int it = 0; it < 2500000 && raw_conflicts > 0; ++it) {
        if ((it & 32767) == 0 && it > 0) { temp *= 0.88; if (temp < 0.06) temp = 0.25; }
        int p1 = (int)(rng() % (n * n));
        if (it % 5 != 0) {
            for (int t = 0; t < 20; ++t) {
                int c = (int)(rng() % (n * n));
                if (cell_conf(c) > 0) { p1 = c; break; }
            }
        }
        int p2 = (int)(rng() % (n * n));
        if (p1 == p2) continue;
        int a = grid[p1], b = grid[p2];
        long long old_w = w_conflicts;
        add_cell(p1, a, -1); add_cell(p2, b, -1);
        add_cell(p1, b, 1);  add_cell(p2, a, 1);
        long long delta = w_conflicts - old_w;
        if (delta <= 0 || (delta <= 4 && uniform_real_distribution<double>(0.0, 1.0)(rng) < exp(-(double)delta / temp))) {
            swap(grid[p1], grid[p2]);
        } else {
            add_cell(p1, b, -1); add_cell(p2, a, -1);
            add_cell(p1, a, 1);  add_cell(p2, b, 1);
        }
    }
    if (raw_conflicts != 0) return false;
    out_mat.resize(n * n);
    for (int pos = 0; pos < n * n; ++pos) out_mat[pos] = all_vals[grid[pos]];
    return audit_grid(n, M, out_mat);
}

int main() {
    const int MAX_N = 50;
    const string out_path = "/home/antigravity/erdos_straus_lab/discoveries/a237586_results.txt";
    ofstream fout(out_path);
    assert(fout.is_open());

    auto ts = chrono::steady_clock::now();
    for (int n = 1; n <= MAX_N; ++n) {
        auto [lb, ps] = exact_pigeonhole_lower_bound(n);
        if (n <= (int)OEIS_A237586.size()) assert(lb == OEIS_A237586[n - 1]);

        vector<int> mat;
        bool ok = false;
        for (uint64_t s = 1; s <= 40 && !ok; ++s) {
            ok = construct_witness_grid(n, lb, ps, s * 1000003ULL + (uint64_t)n, mat);
        }
        assert(ok);
        assert(audit_grid(n, lb, mat));

        fout << n << " " << lb << " ";
        for (int r = 0; r < n; ++r) {
            if (r) fout << ";";
            for (int c = 0; c < n; ++c) {
                if (c) fout << ",";
                fout << mat[r * n + c];
            }
        }
        fout << "\n";

        double tot = chrono::duration<double>(chrono::steady_clock::now() - ts).count();
        if (n <= 10 || n % 5 == 0 || n >= 45) {
            cout << "A237586(" << n << ") = " << lb << "  [certified " << n << "x" << n << " grid, tot=" << tot << "s]\n" << flush;
        }
    }
    fout.close();
    double tot = chrono::duration<double>(chrono::steady_clock::now() - ts).count();
    cout << "DONE A237586 n=1.." << MAX_N << " proven & explicitly constructed in " << tot << "s -> " << out_path << "\n";
    return 0;
}
