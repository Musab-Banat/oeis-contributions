#include <algorithm>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <vector>

using namespace std;
using u64 = uint64_t;

static const vector<u64> OEIS_A326033 = {
    0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,
    2,0,0,1,1,0,3,0,0,1,1,0,8,0,8,4,3,0,11,5,
    3,4,5,0,30,2,9,9,20,3,37,6,18,16,37,20,71,12,37,40
};

// 192-bit mask (supports n <= 190 cleanly)
struct Mask {
    u64 w[3] = {0ULL, 0ULL, 0ULL};
};

static inline Mask shl_only(const Mask& a, int sh) {
    Mask r;
    int ws = sh >> 6, bs = sh & 63;
    if (bs == 0) {
        for (int i = 0; i + ws < 3; ++i) r.w[i + ws] = a.w[i];
    } else {
        for (int i = 0; i + ws < 3; ++i) {
            r.w[i + ws] |= (a.w[i] << bs);
            if (i + ws + 1 < 3) r.w[i + ws + 1] |= (a.w[i] >> (64 - bs));
        }
    }
    return r;
}

static inline Mask shl_or(const Mask& a, int sh) {
    Mask r = a;
    Mask s = shl_only(a, sh);
    r.w[0] |= s.w[0];
    r.w[1] |= s.w[1];
    r.w[2] |= s.w[2];
    return r;
}

static inline bool has_hit_sh(const Mask& cur, const Mask& src, int sh) {
    int ws = sh >> 6, bs = sh & 63;
    if (bs == 0) {
        for (int i = 0; i + ws < 3; ++i)
            if (cur.w[i + ws] & src.w[i]) return true;
    } else {
        for (int i = 0; i + ws < 3; ++i) {
            if (cur.w[i + ws] & (src.w[i] << bs)) return true;
            if (i + ws + 1 < 3 && (cur.w[i + ws + 1] & (src.w[i] >> (64 - bs)))) return true;
        }
    }
    return false;
}

// ============================================================================
// Solver A: Descending Multi-Word Bitmask DFS + Prefix/Suffix S_{-u} DP (n=1..160)
// Theorem: For a knapsack partition y with part u appearing m_u >= 1 times,
// adding an extra copy of u creates a duplicate submultiset sum iff
//   (S_y intersect (S_{-u} + (m_u + 1)*u)) != empty,
// where S_{-u} is the set of submultiset sums of y with all copies of u removed.
// ============================================================================
static vector<u64> solve_A(int MAXN) {
    vector<u64> counts(MAXN + 1, 0);
    struct Part { int v, m; };
    vector<Part> parts;

    auto dfs = [&](auto& self, int s, int prev_v, int prev_m, const Mask& mcur, const Mask& mnoprev) -> void {
        if (s > 0) {
            int r = (int)parts.size();
            Mask pref[32];
            pref[0].w[0] = 1ULL;
            for (int i = 1; i < r; ++i) {
                int v = parts[i - 1].v, m = parts[i - 1].m;
                Mask cur = pref[i - 1];
                for (int c = 1; c <= m; ++c) {
                    Mask sh = shl_only(pref[i - 1], c * v);
                    cur.w[0] |= sh.w[0]; cur.w[1] |= sh.w[1]; cur.w[2] |= sh.w[2];
                }
                pref[i] = cur;
            }
            bool ok = true;
            for (int i = r - 1; i >= 0; --i) {
                int v = parts[i].v, m = parts[i].m;
                Mask cur = pref[i];
                for (int j = i + 1; j < r; ++j) {
                    int vj = parts[j].v, mj = parts[j].m;
                    Mask old = cur;
                    for (int c = 1; c <= mj; ++c) {
                        Mask sh = shl_only(old, c * vj);
                        cur.w[0] |= sh.w[0]; cur.w[1] |= sh.w[1]; cur.w[2] |= sh.w[2];
                    }
                }
                if (!has_hit_sh(mcur, cur, (m + 1) * v)) {
                    ok = false;
                    break;
                }
            }
            if (ok) counts[s]++;
        }
        int lim = MAXN - s;
        if (prev_v > 0 && prev_v <= lim) {
            int nm = prev_m + 1;
            int sh = nm * prev_v;
            if (!has_hit_sh(mcur, mnoprev, sh)) {
                Mask nxt = mcur;
                Mask s2 = shl_only(mnoprev, sh);
                nxt.w[0] |= s2.w[0]; nxt.w[1] |= s2.w[1]; nxt.w[2] |= s2.w[2];
                parts.back().m = nm;
                self(self, s + prev_v, prev_v, nm, nxt, mnoprev);
                parts.back().m = prev_m;
            }
        }
        int max_new = (prev_v > 0) ? min(prev_v - 1, lim) : lim;
        for (int v = max_new; v >= 1; --v) {
            if (!has_hit_sh(mcur, mcur, v)) {
                Mask nxt = shl_or(mcur, v);
                parts.push_back({v, 1});
                self(self, s + v, v, 1, nxt, mcur);
                parts.pop_back();
            }
        }
    };

    Mask m0; m0.w[0] = 1ULL;
    dfs(dfs, 0, 0, 0, m0, m0);
    return counts;
}

// ============================================================================
// Solver B: Independent Ascending DFS + Direct Scratch Submultiset Rebuilding (n=1..130)
// ============================================================================
static vector<u64> solve_B(int MAXN) {
    vector<u64> counts(MAXN + 1, 0);
    struct Part { int v, m; };
    vector<Part> parts;

    auto is_maximal_direct = [&](const Mask& mcur) -> bool {
        int r = (int)parts.size();
        for (int skip = 0; skip < r; ++skip) {
            Mask s_excl;
            s_excl.w[0] = 1ULL;
            for (int j = 0; j < r; ++j) {
                if (j == skip) continue;
                int vj = parts[j].v, mj = parts[j].m;
                Mask old = s_excl;
                for (int c = 1; c <= mj; ++c) {
                    Mask sh = shl_only(old, c * vj);
                    s_excl.w[0] |= sh.w[0]; s_excl.w[1] |= sh.w[1]; s_excl.w[2] |= sh.w[2];
                }
            }
            int u = parts[skip].v, mu = parts[skip].m;
            if (!has_hit_sh(mcur, s_excl, (mu + 1) * u)) return false;
        }
        return true;
    };

    auto dfs = [&](auto& self, int s, int prev_v, int prev_m, const Mask& mcur, const Mask& mnoprev) -> void {
        if (s > 0 && is_maximal_direct(mcur)) counts[s]++;
        int lim = MAXN - s;
        if (prev_v > 0 && prev_v <= lim) {
            int nm = prev_m + 1;
            int sh = nm * prev_v;
            if (!has_hit_sh(mcur, mnoprev, sh)) {
                Mask nxt = mcur;
                Mask s2 = shl_only(mnoprev, sh);
                nxt.w[0] |= s2.w[0]; nxt.w[1] |= s2.w[1]; nxt.w[2] |= s2.w[2];
                parts.back().m = nm;
                self(self, s + prev_v, prev_v, nm, nxt, mnoprev);
                parts.back().m = prev_m;
            }
        }
        int min_new = (prev_v > 0) ? prev_v + 1 : 1;
        for (int v = min_new; v <= lim; ++v) {
            if (!has_hit_sh(mcur, mcur, v)) {
                Mask nxt = shl_or(mcur, v);
                parts.push_back({v, 1});
                self(self, s + v, v, 1, nxt, mcur);
                parts.pop_back();
            }
        }
    };

    Mask m0; m0.w[0] = 1ULL;
    dfs(dfs, 0, 0, 0, m0, m0);
    return counts;
}

// ============================================================================
// Brute-force check via unrestricted integer partitions + explicit vector submultiset sums (n=1..32)
// ============================================================================
static u64 bruteforce_max_ks(int n) {
    u64 cnt = 0;
    vector<pair<int, int>> parts;
    auto is_ks = [&](const vector<pair<int, int>>& ps) -> bool {
        vector<int> sums = {0};
        for (auto pr : ps) {
            int v = pr.first, m = pr.second;
            size_t base = sums.size();
            for (int c = 1; c <= m; ++c) {
                for (size_t i = 0; i < base; ++i) {
                    int ns = sums[i] + c * v;
                    for (int old_s : sums) {
                        if (old_s == ns) return false;
                    }
                    sums.push_back(ns);
                }
            }
        }
        return true;
    };
    auto gen = [&](auto& self, int rem, int max_v) -> void {
        if (rem == 0) {
            if (!is_ks(parts)) return;
            for (size_t i = 0; i < parts.size(); ++i) {
                parts[i].second++;
                bool still_ks = is_ks(parts);
                parts[i].second--;
                if (still_ks) return;
            }
            cnt++;
            return;
        }
        for (int v = min(rem, max_v); v >= 1; --v) {
            for (int m = 1; m * v <= rem; ++m) {
                parts.push_back({v, m});
                self(self, rem - m * v, v - 1);
                parts.pop_back();
            }
        }
    };
    gen(gen, n, n);
    return cnt;
}

int main() {
    const int MAXN = 160;
    const int MAXB = 130;

    auto t0 = chrono::steady_clock::now();
    vector<u64> ansA = solve_A(MAXN);
    double dtA = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    cout << "[A326033] Solver A (1.." << MAXN << ") finished in " << dtA << "s" << endl;

    // 1) OEIS match 1..60
    for (int n = 1; n <= 60; ++n) {
        if (ansA[n] != OEIS_A326033[n - 1]) {
            cerr << "OEIS MISMATCH at n=" << n << " got=" << ansA[n] << " oeis=" << OEIS_A326033[n - 1] << endl;
            return 1;
        }
    }
    cout << "[A326033] OEIS 60/60 match OK" << endl;

    // 2) Independent Ascending Solver B check 1..130
    auto tB = chrono::steady_clock::now();
    vector<u64> ansB = solve_B(MAXB);
    double dtB = chrono::duration<double>(chrono::steady_clock::now() - tB).count();
    for (int n = 1; n <= MAXB; ++n) {
        if (ansA[n] != ansB[n]) {
            cerr << "SOLVER B MISMATCH at n=" << n << endl;
            return 1;
        }
    }
    cout << "[A326033] Independent Ascending Solver B 1.." << MAXB << " match OK (" << dtB << "s)" << endl;

    // 3) Exhaustive partition enumeration brute-force 1..32
    for (int n = 1; n <= 32; ++n) {
        if (ansA[n] != bruteforce_max_ks(n)) {
            cerr << "BRUTEFORCE MISMATCH at n=" << n << endl;
            return 1;
        }
    }
    cout << "[A326033] Brute-force partition enumeration 1..32 OK" << endl;

    ofstream fout("/home/antigravity/erdos_straus_lab/discoveries/a326033_results.txt");
    fout << "# A326033: Number of knapsack partitions of n maximal under repeating an existing part\n";
    fout << "# Verified 1.." << MAXN << " against OEIS 1..60, ascending bitmask 1.." << MAXB << ", and exhaustive brute force 1..32\n";
    for (int n = 1; n <= MAXN; ++n) {
        fout << n << " " << ansA[n] << "\n";
    }
    fout.close();
    cout << "[A326033] a(60)=" << ansA[60] << " a(100)=" << ansA[100] << " a(" << MAXN << ")=" << ansA[MAXN] << endl;
    return 0;
}
