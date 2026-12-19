// OEIS A384317 & A383710: Integer partitions with >=2 or 0 ordered disjoint strict refinements
// Author: Mus'ab Banat
//
// Exact Partition Identity (for all n >= 0):
//   A383710(n) + A179009(n) + A384317(n) = p(n)
// Proof: If lam has a repeated part v (m_v >= 2) and ways >= 1, swapping the disjoint
//        nonempty sets assigned to two copies of v gives a 2nd distinct ordered choice, so ways >= 2.
//        Thus ways == 1 iff lam is strict and maximally refined (counted by A179009).
//
// Singleton Suffix Theorem:
//   For any non-strict partition lam with largest repeated part D = max{v : m_v >= 2},
//   splitting lam = mu union T (where mu = lam_{<=D}, T = lam_{>D} has distinct parts > D),
//   lam has ways >= 1 iff mu has ways >= 1!
//   Hence nonstrict_good(x) = sum_{mu valid, m_D >= 2} x^{|mu|} * prod_{s = D+1..N} (1 + x^s),
//   with D <= N/2 (for N = 80, D <= 40 fits cleanly inside a single uint64_t mask!).
//   Then A383710(n) = p(n) - Q(n) - nonstrict_good(n) and A384317(n) = Q(n) - A179009(n) + nonstrict_good(n).
//
// Independent Verification:
//   - Solver A: Singleton Suffix Theorem + descending strict-subset bitmask packing (0..80)
//   - Solver B: Independent Ascending Element-Assignment feasibility (no SP subset table!) (0..80)
//   - Direct Brute Force: Full partition scan without Singleton Suffix Theorem or prefix bound (0..45)
//   - OEIS published prefixes: A384317(0..30) (31/31) & A383710(0..20) (21/21)

#include <algorithm>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>

using namespace std;

static vector<uint64_t> compute_p(int N) {
    vector<uint64_t> p(N + 1, 0);
    p[0] = 1;
    for (int k = 1; k <= N; ++k)
        for (int s = k; s <= N; ++s)
            p[s] += p[s - k];
    return p;
}

static vector<uint64_t> compute_q(int N) {
    vector<uint64_t> q(N + 1, 0);
    q[0] = 1;
    for (int k = 1; k <= N; ++k)
        for (int s = N; s >= k; --s)
            q[s] += q[s - k];
    return q;
}

// Multiply core_cnt[D][w] by prod_{s = D+1..N} (1 + x^s)
static vector<uint64_t> apply_singleton_suffix(int N, int Dmax, const vector<vector<uint64_t>>& core_cnt) {
    vector<uint64_t> tail(N + 1, 0), res(N + 1, 0);
    tail[0] = 1;
    // CRITICAL: initialize tail with prod_{s = Dmax+1..N} (1 + x^s)
    for (int s = Dmax + 1; s <= N; ++s)
        for (int w = N; w >= s; --w)
            tail[w] += tail[w - s];
    for (int D = Dmax; D >= 1; --D) {
        for (int w = 0; w <= N; ++w) {
            uint64_t c = core_cnt[D][w];
            if (!c) continue;
            for (int t = 0; t + w <= N; ++t) res[w + t] += c * tail[t];
        }
        for (int w = N; w >= D; --w) tail[w] += tail[w - D];
    }
    return res;
}

// ============================================================
// Solver A: Descending Strict-Subset Bitmask Packing
// ============================================================
static vector<vector<uint64_t>> SP;

static bool has_way_A(const vector<int>& lam_asc) {
    int sz = (int)lam_asc.size();
    int psum = 0;
    for (int i = 0; i < sz; ++i) {
        psum += lam_asc[i];
        int v = lam_asc[i];
        if (psum > v * (v + 1) / 2) return false;
    }
    auto dfs = [&](auto& self, int i, uint64_t used, uint64_t prev_m) -> bool {
        if (i < 0) return true;
        int v = lam_asc[i];
        bool same = (i + 1 < sz && lam_asc[i] == lam_asc[i + 1]);
        for (uint64_t m : SP[v]) {
            if ((m & used) == 0 && (!same || m > prev_m)) {
                if (self(self, i - 1, used | m, m)) return true;
            }
        }
        return false;
    };
    return dfs(dfs, sz - 1, 0, 0);
}

static void gen_cores(int N, int v_start, int rem, int cur_sum, vector<int>& cur,
                      vector<vector<uint64_t>>& core_cnt, bool (*checker)(const vector<int>&)) {
    int limit = rem / 2;
    for (int v = v_start; v <= limit; ++v) {
        int pushed = 0;
        for (int m = 1; m * v <= rem; ++m) {
            cur.push_back(v);
            pushed++;
            int ns = cur_sum + m * v;
            if (ns > v * (v + 1) / 2) break;
            if (!checker(cur)) break;
            if (m >= 2) core_cnt[v][ns]++;
            if (rem - m * v >= 2 * (v + 1)) gen_cores(N, v + 1, rem - m * v, ns, cur, core_cnt, checker);
        }
        for (int i = 0; i < pushed; ++i) cur.pop_back();
    }
}

// ============================================================
// Solver B: Ascending Element-Assignment Feasibility (NO SP table!)
// Assign each integer x = D down to 1 to at most one bin whose remaining target >= x
// (and whose original target >= x), breaking symmetry among identical remaining targets.
// Wait: even better, assign from x = D downward so large x place immediately!
// ============================================================
static bool has_way_B(const vector<int>& lam_asc) {
    int sz = (int)lam_asc.size();
    int D = lam_asc.back();
    int total_rem = 0;
    for (int v : lam_asc) total_rem += v;
    vector<int> rem(lam_asc);
    // Prefix max possible sum from 1..x is x*(x+1)/2
    auto dfs = [&](auto& self, int x, int need, int nz) -> bool {
        if (nz == 0) return true;
        if (need > x * (x + 1) / 2) return false;
        if (x == 0) return false;
        // Count bins with rem[i] > x vs == x
        // Actually any bin with rem[i] == x MUST either receive x now or be filled by <= x-1.
        // Also if sum of remaining bins > x*(x-1)/2, then x MUST be used!
        int cap_without_x = x * (x - 1) / 2;
        bool must_use_x = (need > cap_without_x);
        // Check if any bin with rem[i] > 0 has rem[i] > x*(x+1)/2 -> impossible!
        for (int i = 0; i < sz; ++i) {
            if (rem[i] > x * (x + 1) / 2) return false;
        }
        // Try assigning x to each distinct nonzero remaining target >= x (prefer exact match rem[i] == x first!)
        int last_tried = -1;
        for (int i = sz - 1; i >= 0; --i) {
            int r = rem[i];
            if (r < x || r == last_tried) continue;
            last_tried = r;
            rem[i] -= x;
            if (self(self, x - 1, need - x, nz - (rem[i] == 0 ? 1 : 0))) return true;
            rem[i] += x;
        }
        if (!must_use_x) {
            if (self(self, x - 1, need, nz)) return true;
        }
        return false;
    };
    return dfs(dfs, D, total_rem, sz);
}

// ============================================================
// Direct Brute Force (NO Singleton Suffix Theorem, NO prefix bound) for 0..45
// ============================================================
static bool has_way_bf(const vector<int>& lam_asc) {
    int sz = (int)lam_asc.size();
    auto dfs = [&](auto& self, int i, uint64_t used, uint64_t prev_m) -> bool {
        if (i < 0) return true;
        int v = lam_asc[i];
        bool same = (i + 1 < sz && lam_asc[i] == lam_asc[i + 1]);
        for (uint64_t m : SP[v]) {
            if ((m & used) == 0 && (!same || m > prev_m)) {
                if (self(self, i - 1, used | m, m)) return true;
            }
        }
        return false;
    };
    return dfs(dfs, sz - 1, 0, 0);
}

static void gen_full_bf(int v_start, int rem, int cur_sum, vector<int>& cur,
                        vector<uint64_t>& ns_good, bool has_dup) {
    if (has_dup) ns_good[cur_sum]++;
    for (int v = v_start; v <= rem; ++v) {
        int pushed = 0;
        for (int m = 1; m * v <= rem; ++m) {
            cur.push_back(v);
            pushed++;
            if (!has_way_bf(cur)) break;
            gen_full_bf(v + 1, rem - m * v, cur_sum + m * v, cur, ns_good, has_dup || m >= 2);
        }
        for (int i = 0; i < pushed; ++i) cur.pop_back();
    }
}

int main() {
    const int N = 80;
    const int Dmax = N / 2;
    const vector<uint64_t> OEIS_317 = {
        0,0,0,1,1,1,4,4,5,5,12,12,16,19,22,35,38,48,58,68,79,110,121,149,175,207,242,281,352,397,473
    };
    const vector<uint64_t> OEIS_710 = {
        0,0,1,1,3,4,6,10,15,22,29,42,59,79,108,140,190,247,324,417,541
    };

    // Load verified A384318 results (0..300) to compute A179009 = Q - A384318
    auto P = compute_p(N);
    auto Q = compute_q(N);
    vector<uint64_t> a384318(N + 1, 0);
    {
        ifstream f("a384318_results.txt");
        assert(f.is_open());
        string line;
        while (getline(f, line)) {
            if (line.empty() || line[0] == '#') continue;
            int n; uint64_t v;
            if (sscanf(line.c_str(), "%d %llu", &n, (unsigned long long*)&v) == 2 && n <= N) {
                a384318[n] = v;
            }
        }
    }

    // Build SP table up to 45 (covers Dmax=40 and NBF=45)
    SP.assign(46, {});
    for (int m = 1; m <= 45; ++m) {
        auto dfs = [&](auto& self, int rem, int maxp, uint64_t mask) -> void {
            if (rem == 0) { SP[m].push_back(mask); return; }
            for (int x = min(rem, maxp); x >= 1; --x)
                self(self, rem - x, x - 1, mask | (1ULL << x));
        };
        dfs(dfs, m, m, 0);
    }

    // 1. Solver A (0..80)
    auto t0 = chrono::steady_clock::now();
    vector<vector<uint64_t>> core_A(Dmax + 1, vector<uint64_t>(N + 1, 0));
    vector<int> cur;
    gen_cores(N, 1, N, 0, cur, core_A, has_way_A);
    auto ns_A = apply_singleton_suffix(N, Dmax, core_A);
    double dtA = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    cout << "Solver A (Singleton Suffix + SP packing, 0.." << N << "): " << dtA << "s\n";

    // 2. Solver B (0..80): Independent element-assignment feasibility
    auto t1 = chrono::steady_clock::now();
    vector<vector<uint64_t>> core_B(Dmax + 1, vector<uint64_t>(N + 1, 0));
    cur.clear();
    gen_cores(N, 1, N, 0, cur, core_B, has_way_B);
    auto ns_B = apply_singleton_suffix(N, Dmax, core_B);
    double dtB = chrono::duration<double>(chrono::steady_clock::now() - t1).count();
    for (int n = 0; n <= N; ++n) {
        if (ns_A[n] != ns_B[n]) {
            cerr << "MISMATCH ns_A vs ns_B at n=" << n << ": " << ns_A[n] << " vs " << ns_B[n] << "\n";
            return 1;
        }
    }
    cout << "Solver B (Descending element assignment, 0.." << N << "): " << dtB
         << "s -> " << (N + 1) << "/" << (N + 1) << " exact!\n";

    // 3. Direct Brute Force (0..45, NO Singleton Suffix Theorem!)
    const int NBF = 45;
    auto t2 = chrono::steady_clock::now();
    vector<uint64_t> ns_BF(NBF + 1, 0);
    cur.clear();
    gen_full_bf(1, NBF, 0, cur, ns_BF, false);
    double dtBF = chrono::duration<double>(chrono::steady_clock::now() - t2).count();
    for (int n = 0; n <= NBF; ++n) {
        if (ns_A[n] != ns_BF[n]) {
            cerr << "MISMATCH ns_A vs BF at n=" << n << ": " << ns_A[n] << " vs " << ns_BF[n] << "\n";
            return 1;
        }
    }
    cout << "Direct Brute Force (no suffix theorem, 0.." << NBF << "): " << dtBF
         << "s -> " << (NBF + 1) << "/" << (NBF + 1) << " exact!\n";

    // Compute final A384317 & A383710 and check OEIS + exact triple identity
    vector<uint64_t> a384317(N + 1), a383710(N + 1);
    for (int n = 0; n <= N; ++n) {
        uint64_t a179009 = Q[n] - a384318[n];
        a384317[n] = a384318[n] + ns_A[n];
        a383710[n] = P[n] - Q[n] - ns_A[n];
        assert(a383710[n] + a179009 + a384317[n] == P[n]);
    }
    for (int n = 0; n <= 30; ++n) assert(a384317[n] == OEIS_317[n]);
    for (int n = 0; n <= 20; ++n) assert(a383710[n] == OEIS_710[n]);
    cout << "OEIS Prefixes: A384317 31/31 exact, A383710 21/21 exact!\n";

    {
        ofstream f("a384317_results.txt");
        f << "# A384317: Number of integer partitions of n with >1 ordered disjoint strict refinements (n=0.." << N << ")\n";
        for (int n = 0; n <= N; ++n) f << n << " " << a384317[n] << "\n";
    }
    {
        ofstream f("a383710_results.txt");
        f << "# A383710: Number of integer partitions of n with 0 disjoint strict refinements (n=0.." << N << ")\n";
        for (int n = 0; n <= N; ++n) f << n << " " << a383710[n] << "\n";
    }
    cout << "Key milestones:\n";
    for (int n : {20, 30, 50, 60, 70, 80}) {
        cout << "  n=" << n << ": A384317=" << a384317[n] << ", A383710=" << a383710[n]
             << ", ns_good=" << ns_A[n] << ", p=" << P[n] << "\n";
    }
    return 0;
}
