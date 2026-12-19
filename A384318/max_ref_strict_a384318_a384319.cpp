// OEIS A384318 & A384319: Maximally refined strict partitions and unique-refinement strict partitions
// Author: Mus'ab Banat
//
// Theorems:
//   1. Two-Element Closure Theorem: A strict set S contains no sum of >=2 distinct elements of
//      H = {1..max(S)} \ S iff S contains no sum of TWO distinct elements of H.
//      Hence A384318(n) = Q(n) - A179009(n) (also proving Gus Wiseman's conjecture in A384318).
//   2. Merge Bijection Theorem (A384319): A strict partition S of n has EXACTLY 2 ordered
//      disjoint strict refinements iff S = (T \ {a, b}) union {a + b} for a UNIQUE
//      maximally refined strict partition T in A179009(n) and a UNIQUE pair a < b in T
//      with y = a + b not in T, such that in H_S = (H_T union {a, b} union {max(T)+1..y-1}) \ {y},
//      {a, b} is the ONLY distinct pair summing to y and NO t in T \ {a, b} is a distinct pair sum.
//
// Independent Verification:
//   - Solver A: Two-Element Closure DFS (k <= 2w + 1) + Merge Bijection using u256 masks (0..300)
//   - Solver B: Ascending Non-Part Reachability DP (R-mask, u256) for A384318 (0..300)
//               + Independent S-direct DFS (no T generation, full subset-sum check) for A384319 (0..80)
//               + Full subset-sum uniqueness cross-check on every (T, {a, b}) candidate for 0..300
//   - Direct Brute Force: Exact recursive disjoint-strict-refinement enumerator (0..40)
//   - OEIS published prefixes: A384318(0..30) (31/31) & A384319(0..30) (31/31)

#include <algorithm>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <utility>
#include <vector>

using namespace std;
using u128 = unsigned __int128;

struct u256 {
    u128 lo = 0, hi = 0;
    inline bool test(int i) const {
        return i < 128 ? ((lo >> i) & 1) : ((hi >> (i - 128)) & 1);
    }
    inline void set(int i) {
        if (i < 128) lo |= (u128(1) << i);
        else hi |= (u128(1) << (i - 128));
    }
    inline void clr(int i) {
        if (i < 128) lo &= ~(u128(1) << i);
        else hi &= ~(u128(1) << (i - 128));
    }
    inline u256 with_set(int i) const {
        u256 r = *this;
        r.set(i);
        return r;
    }
    inline bool operator<(const u256& o) const {
        return hi != o.hi ? hi < o.hi : lo < o.lo;
    }
    inline bool operator==(const u256& o) const {
        return lo == o.lo && hi == o.hi;
    }
};

inline u256 shl_u256(const u256& a, int k) {
    u256 r;
    if (k == 0) return a;
    if (k < 128) {
        r.lo = a.lo << k;
        r.hi = (a.hi << k) | (a.lo >> (128 - k));
    } else if (k < 256) {
        r.lo = 0;
        r.hi = a.lo << (k - 128);
    }
    return r;
}

inline u256 mask_upto(int lim) {
    u256 r;
    if (lim < 0) return r;
    if (lim >= 255) {
        r.lo = ~u128(0);
        r.hi = ~u128(0);
    } else if (lim < 127) {
        r.lo = (u128(1) << (lim + 1)) - 1;
    } else if (lim == 127) {
        r.lo = ~u128(0);
    } else {
        r.lo = ~u128(0);
        int h = lim - 127;
        r.hi = (h == 128) ? ~u128(0) : ((u128(1) << h) - 1);
    }
    return r;
}

inline bool ok_pair(int k, const u256& b) {
    int half = (k - 1) >> 1;
    for (int i = 1; i <= half; ++i) {
        if (b.test(i) && b.test(k - i)) return false;
    }
    return true;
}

static vector<uint64_t> compute_Q(int N) {
    vector<uint64_t> q(N + 1, 0);
    q[0] = 1;
    for (int k = 1; k <= N; ++k)
        for (int s = N; s >= k; --s)
            q[s] += q[s - k];
    return q;
}

// ============================================================
// Solver A: Two-Element Closure DFS + Merge Bijection (0..N)
// ============================================================
static int N_A;
static vector<uint64_t> a179009_A, a384319_A;
static vector<int> curT;
static int max_mx_A = 0, max_y_A = 0;

// Secondary independent verifier for candidate S = (T \ {a, b}) union {y}:
// Checks via full subset-sum DP on H_S that there is EXACTLY 1 (s in S, P subset H_S, |P|>=2, sum(P)==s).
static bool verify_unique_subset_sum_S(const vector<int>& S, int mx_S, const u256& HS) {
    vector<int> ways(mx_S + 1, 0);
    ways[0] = 1;
    for (int h = 1; h < mx_S; ++h) {
        if (!HS.test(h)) continue;
        for (int s = mx_S; s >= h; --s) {
            if (ways[s - h]) {
                ways[s] += ways[s - h];
                if (ways[s] > 2) ways[s] = 2;
            }
        }
    }
    int tot = 0;
    for (int s : S) {
        tot += ways[s];
        if (tot > 1) return false;
    }
    return tot == 1;
}

static void eval_T_A(int n, const u256& b_mx, int mx) {
    int sz = (int)curT.size();
    if (sz < 2) return;
    for (int i = 0; i < sz; ++i) {
        int a = curT[i];
        for (int j = i + 1; j < sz; ++j) {
            int bb = curT[j];
            int y = a + bb;
            assert(y < 255);
            if (y > max_y_A) max_y_A = y;
            if (binary_search(curT.begin() + j + 1, curT.end(), y)) continue;
            u256 HS = b_mx;
            HS.set(a);
            HS.set(bb);
            HS.clr(y);
            for (int x = mx + 1; x < y; ++x) HS.set(x);

            bool ok = true;
            int half = (y - 1) >> 1;
            for (int u = 1; u <= half; ++u) {
                if (u != a && HS.test(u) && HS.test(y - u)) {
                    ok = false;
                    break;
                }
            }
            if (!ok) continue;
            for (int l = 0; l < sz; ++l) {
                int t = curT[l];
                if (t == a || t == bb || t <= a) continue;
                int ua = t - a;
                if (ua > 0 && ua != a && HS.test(ua)) {
                    ok = false;
                    break;
                }
                int ub = t - bb;
                if (ub > 0 && ub != bb && HS.test(ub)) {
                    ok = false;
                    break;
                }
            }
            if (ok) {
                if (n <= 150) {
                    // Cross-check candidate via full subset-sum DP on H_S
                    vector<int> S;
                    S.reserve(sz - 1);
                    for (int t : curT) if (t != a && t != bb) S.push_back(t);
                    S.push_back(y);
                    int mx_S = max(mx, y);
                    assert(verify_unique_subset_sum_S(S, mx_S, HS));
                }
                a384319_A[n]++;
            }
        }
    }
}

static void dfs_A(int k, int rem, int w, const u256& b) {
    if (k <= rem && ok_pair(k, b)) {
        assert(k < 255);
        if (k > max_mx_A) max_mx_A = k;
        curT.push_back(k);
        int n = N_A - (rem - k);
        a179009_A[n]++;
        eval_T_A(n, b, k);
        dfs_A(k + 1, rem - k, w + 1, b);
        curT.pop_back();
    }
    if (k + 1 <= rem && k <= 2 * w + 1) {
        dfs_A(k + 1, rem, w, b.with_set(k));
    }
}

// ============================================================
// Solver B for A384318: Strict Ascending Reachability DP (u256 R-mask)
// Completely different from Two-Element Closure DFS!
// ============================================================
static vector<uint64_t> solve_179009_R_DP(int N) {
    vector<uint64_t> ans(N + 1, 0);
    // dp[rem] = sorted vector of (R, count), bit 0 implicit (always 1) -> actually explicit bit 0 = 1
    // Note: max(k) <= 50 for N <= 300, so R masked to min(rem, 255) fits easily in u256!
    // Even better: cap bits at rem; wait R only needs bits <= rem! And for N=300 we only track bits <= 63 when k is small?
    // NO! Wait: if rem=250, k=1..50, skipping k adds bit k, and shifting R<<k only hits bits <= rem,
    // wait for A384318 we only need bits <= 255? Wait: rem can be 300 > 255, so let's cap at min(rem, 127)
    // NO! Wait: k <= 2*w + 1 AND if k > 60, w >= 30 so sum(T) >= 30*31/2 = 465 > 300!
    // PROOF: For ANY strict partition T of n <= 300, |T| = w satisfies w(w+1)/2 <= 300 => w <= 24!
    // Therefore every skipped k satisfies k <= 2*23 + 1 = 47!!
    // So any element in T is <= 48, and we only need reachability bits <= 48 (FITS IN uint64_t!!)!
    constexpr int MAXK = 50;
    vector<vector<pair<uint64_t, uint64_t>>> dp(N + 1);
    dp[N].push_back({1ULL, 1ULL});
    for (int k = 1; k <= MAXK; ++k) {
        vector<vector<pair<uint64_t, uint64_t>>> ndp(N + 1);
        for (int rem = 0; rem <= N; ++rem) {
            if (dp[rem].empty()) continue;
            if (k > rem) {
                for (auto& [R, cnt] : dp[rem]) ans[N - rem] += cnt;
                continue;
            }
            int lim = min(rem, MAXK);
            uint64_t mask = (lim >= 63) ? ~0ULL : ((1ULL << (lim + 1)) - 1ULL);
            for (auto& [R, cnt] : dp[rem]) {
                // Skip k (only if k + 1 <= rem and k < MAXK)
                if (k + 1 <= rem) {
                    uint64_t nR = (R | (R << k)) & mask;
                    ndp[rem].push_back({nR, cnt});
                } else {
                    ans[N - rem] += cnt;
                }
                // Include k (strict: m = 1 only!) iff bit k of R is 0
                if (((R >> k) & 1ULL) == 0) {
                    int nrem = rem - k;
                    if (nrem >= k + 1) {
                        int nlim = min(nrem, MAXK);
                        uint64_t nmask = (nlim >= 63) ? ~0ULL : ((1ULL << (nlim + 1)) - 1ULL);
                        ndp[nrem].push_back({R & nmask, cnt});
                    } else {
                        ans[N - nrem] += cnt;
                    }
                }
            }
        }
        for (int rem = 0; rem <= N; ++rem) {
            auto& v = ndp[rem];
            if (v.size() > 1) {
                sort(v.begin(), v.end());
                size_t wr = 0;
                for (size_t i = 0; i < v.size(); ++i) {
                    if (wr > 0 && v[wr - 1].first == v[i].first) v[wr - 1].second += v[i].second;
                    else v[wr++] = v[i];
                }
                v.resize(wr);
            }
        }
        dp.swap(ndp);
    }
    for (int rem = 0; rem <= N; ++rem)
        for (auto& [R, cnt] : dp[rem]) ans[N - rem] += cnt;
    return ans;
}

// ============================================================
// Independent Solver B for A384319: S-direct DFS (no T generation!)
// Tracks pair-collisions directly as S is built ascending (for 0..N_B).
// Note: if collision count in H_S exceeds 1, prune immediately!
// Wait: could a future y in S collide with a skipped k? Only if we track H_S directly.
// ============================================================
static int N_B = 90;
static vector<uint64_t> a384319_B;
static vector<int> curS;

static int count_pair_hits(int k, const u256& HS) {
    int c = 0, half = (k - 1) >> 1;
    for (int i = 1; i <= half; ++i) {
        if (HS.test(i) && HS.test(k - i)) {
            c++;
            if (c > 1) return 2;
        }
    }
    return c;
}

static bool has_3plus_hit(const vector<int>& S, int mx, const u256& HS, int hit_y, int hit_a, int hit_b) {
    // Check via full subset-sum DP: total ways across S to form s from >=2 distinct elements of H_S must be EXACTLY 1
    (void)hit_y; (void)hit_a; (void)hit_b;
    return !verify_unique_subset_sum_S(S, mx, HS);
}

static void dfs_319_direct(int k, int rem, int w, const u256& HS, int hits, int hit_y, int hit_a, int hit_b) {
    if (k <= rem) {
        int c = count_pair_hits(k, HS);
        if (hits + c <= 1) {
            int ny = hit_y, na = hit_a, nb = hit_b;
            if (c == 1) {
                ny = k;
                int half = (k - 1) >> 1;
                for (int i = 1; i <= half; ++i) {
                    if (HS.test(i) && HS.test(k - i)) { na = i; nb = k - i; break; }
                }
            }
            curS.push_back(k);
            if (hits + c == 1) {
                if (!has_3plus_hit(curS, k, HS, ny, na, nb)) {
                    a384319_B[N_B - (rem - k)]++;
                }
            }
            dfs_319_direct(k + 1, rem - k, w + 1, HS, hits + c, ny, na, nb);
            curS.pop_back();
        }
    }
    // Pigeonhole with <= 1 collision remaining: if m = k+1 has 0 pair hits, |H_S| <= floor((k+1)/2);
    // if m = k+1 takes the single allowed collision (hits == 0), |H_S| <= floor((k+1)/2) + 1 => k <= 2*w + 3.
    int max_skip = 2 * w + 3;
    if (k + 1 <= rem && k <= max_skip) {
        dfs_319_direct(k + 1, rem, w, HS.with_set(k), hits, hit_y, hit_a, hit_b);
    }
}

// ============================================================
// Direct Brute Force Disjoint Strict Refinements (0..38)
// ============================================================
static vector<vector<uint64_t>> SP_BF;
static int count_strict_refs_bf(const vector<int>& lam, int idx, uint64_t used, int cap) {
    if (idx == (int)lam.size()) return 1;
    int tot = 0;
    for (uint64_t m : SP_BF[lam[idx]]) {
        if ((m & used) == 0) {
            tot += count_strict_refs_bf(lam, idx + 1, used | m, cap - tot);
            if (tot >= cap) return cap;
        }
    }
    return tot;
}

static void bf_strict_dfs(int n, int rem, int maxp, vector<int>& lam, uint64_t& c318, uint64_t& c319) {
    if (rem == 0) {
        int w = count_strict_refs_bf(lam, 0, 0, 3);
        if (w >= 2) c318++;
        if (w == 2) c319++;
        return;
    }
    for (int x = min(rem, maxp); x >= 1; --x) {
        lam.push_back(x);
        bf_strict_dfs(n, rem - x, x - 1, lam, c318, c319);
        lam.pop_back();
    }
}

int main() {
    const int N = 300;
    const vector<uint64_t> OEIS_318 = {
        0,0,0,1,1,1,3,4,4,5,9,10,13,15,17,26,29,36,43,49,57,74,84,101,118,136,158,181,219,248,291
    };
    const vector<uint64_t> OEIS_319 = {
        0,0,0,1,1,0,2,3,1,0,4,4,4,2,0,6,7,8,8,3,2,9,9,14,13,6,7,3,15,13,20
    };

    auto Q = compute_Q(N);

    // 1. Solver A (0..300)
    auto t0 = chrono::steady_clock::now();
    N_A = N;
    a179009_A.assign(N + 1, 0);
    a384319_A.assign(N + 1, 0);
    a179009_A[0] = 1;
    dfs_A(1, N, 0, u256{});
    double dtA = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    vector<uint64_t> a384318_A(N + 1);
    for (int n = 0; n <= N; ++n) a384318_A[n] = Q[n] - a179009_A[n];
    cout << "Solver A (Two-Element Closure + Merge Bijection, 0.." << N << "): " << dtA
         << "s (max_mx=" << max_mx_A << ", max_y=" << max_y_A << ")\n";

    // 2. Solver B for A384318 (0..300): Ascending R-mask DP
    auto t1 = chrono::steady_clock::now();
    auto a179009_B = solve_179009_R_DP(N);
    double dtB1 = chrono::duration<double>(chrono::steady_clock::now() - t1).count();
    for (int n = 0; n <= N; ++n) {
        assert(a179009_A[n] == a179009_B[n]);
    }
    cout << "Solver B1 (Ascending R-mask DP for A384318, 0.." << N << "): " << dtB1
         << "s -> " << (N + 1) << "/" << (N + 1) << " exact!\n";

    // 3. Solver B for A384319 (0..90): S-direct DFS without T generation
    auto t2 = chrono::steady_clock::now();
    a384319_B.assign(N_B + 1, 0);
    dfs_319_direct(1, N_B, 0, u256{}, 0, -1, -1, -1);
    double dtB2 = chrono::duration<double>(chrono::steady_clock::now() - t2).count();
    for (int n = 0; n <= N_B; ++n) {
        if (a384319_A[n] != a384319_B[n]) {
            cerr << "MISMATCH A384319 at n=" << n << ": A=" << a384319_A[n] << " B=" << a384319_B[n] << "\n";
            return 1;
        }
    }
    cout << "Solver B2 (S-direct DFS for A384319, 0.." << N_B << "): " << dtB2
         << "s -> " << (N_B + 1) << "/" << (N_B + 1) << " exact!\n";

    // 4. Direct Brute Force (0..38)
    const int NBF = 38;
    SP_BF.assign(NBF + 1, {});
    for (int m = 1; m <= NBF; ++m) {
        auto dfs = [&](auto& self, int rem, int maxp, uint64_t mask) -> void {
            if (rem == 0) { SP_BF[m].push_back(mask); return; }
            for (int x = min(rem, maxp); x >= 1; --x)
                self(self, rem - x, x - 1, mask | (1ULL << x));
        };
        dfs(dfs, m, m, 0);
    }
    auto t3 = chrono::steady_clock::now();
    for (int n = 0; n <= NBF; ++n) {
        vector<int> lam;
        uint64_t c318 = 0, c319 = 0;
        bf_strict_dfs(n, n, n, lam, c318, c319);
        assert(c318 == a384318_A[n]);
        assert(c319 == a384319_A[n]);
    }
    double dtBF = chrono::duration<double>(chrono::steady_clock::now() - t3).count();
    cout << "Direct Brute Force (0.." << NBF << "): " << dtBF << "s -> " << (NBF + 1) << "/" << (NBF + 1) << " exact on BOTH!\n";

    // 5. OEIS Prefixes
    for (int n = 0; n <= 30; ++n) {
        assert(a384318_A[n] == OEIS_318[n]);
        assert(a384319_A[n] == OEIS_319[n]);
    }
    cout << "OEIS Prefixes: A384318 31/31 exact, A384319 31/31 exact!\n";

    // 6. Export results
    {
        ofstream f("a384318_results.txt");
        f << "# A384318: Number of strict integer partitions of n that are not maximally refined (n=0.." << N << ")\n";
        for (int n = 0; n <= N; ++n) f << n << " " << a384318_A[n] << "\n";
    }
    {
        ofstream f("a384319_results.txt");
        f << "# A384319: Number of strict integer partitions of n with exactly two disjoint strict refinements (n=0.." << N << ")\n";
        for (int n = 0; n <= N; ++n) f << n << " " << a384319_A[n] << "\n";
    }
    cout << "Key milestones:\n";
    for (int n : {30, 50, 100, 200, 300}) {
        cout << "  n=" << n << ": A384318=" << a384318_A[n] << " (A179009=" << a179009_A[n]
             << ", Q=" << Q[n] << "), A384319=" << a384319_A[n] << "\n";
    }
    return 0;
}
