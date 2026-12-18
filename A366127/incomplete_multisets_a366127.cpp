#include <algorithm>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>

using namespace std;
using u64 = uint64_t;
using u128 = unsigned __int128;

static string to_str128(u128 v) {
    if (v == 0) return "0";
    string s;
    while (v > 0) {
        s.push_back(char('0' + (v % 10)));
        v /= 10;
    }
    reverse(s.begin(), s.end());
    return s;
}

static inline u128 safe_add(u128 a, u128 b) {
    assert(a <= (~(u128)0) - b);
    return a + b;
}

static inline u128 safe_mul(u128 a, u128 b) {
    if (a == 0 || b == 0) return 0;
    assert(a <= (~(u128)0) / b);
    return a * b;
}

static const vector<u64> OEIS_A366127 = {
    1, 2, 4, 6, 11, 15, 25, 35, 53, 72, 108
};

// ============================================================================
// Theorem (Complement-Gap Bijection for Incomplete Multisets):
// Let M be a finite multiset of positive integers with greatest non-subset-sum n.
// By complement symmetry t <-> Sum(M) - t, greatest gap n = Sum(M) - m(M), where
// m(M) >= 1 is the least positive non-subset-sum of M.
// Splitting M into A = {x in M : x < m} and B = {x in M : x > m} (m not in M):
//   1. Sum(A) = R = m - 1 and A is complete (every sorted prefix covers [0..prefix_sum]).
//   2. Every part of B satisfies b >= m + 1 = R + 2, and Sum(B) = Sum(M) - R = n + 1.
// Conversely, any complete multiset A of sum R and any integer partition B of n+1 with
// parts >= R + 2 yields Sum(M) = n + 1 + R and least missing sum R + 1, so max gap = n!
// Notice R + 2 <= min(B) <= n + 1 => R <= n - 1 and Sum(M) <= 2n always!
// ============================================================================

// Solver A: O(N^2) prefix-sum complete multiset DP + descending min-part suffix DP.
static vector<u128> solve_A(int N) {
    vector<vector<u128>> dp(N + 1, vector<u128>(N + 2, 0));
    dp[0][0] = 1;
    for (int R = 0; R < N; ++R) {
        u128 pref = 0;
        int lim = min(N - R, R + 1);
        for (int kp = 1; kp <= lim; ++kp) {
            pref = safe_add(pref, dp[R][kp]);
            if (kp == 1) pref = safe_add(pref, dp[R][0]);
            dp[R + kp][kp] = safe_add(dp[R + kp][kp], pref);
        }
    }
    vector<u128> c(N + 1, 0);
    for (int R = 0; R <= N; ++R) {
        for (int k = 0; k <= N + 1; ++k) c[R] = safe_add(c[R], dp[R][k]);
    }

    int Mmax = N + 1;
    vector<u128> p_ge(Mmax + 1, 0);
    p_ge[0] = 1;
    vector<u128> res(N + 1, 0);

    // Note: for m = Mmax down to 2, at m = R + 2 every n >= R + 1 receives c[R] * p_ge[n+1]
    // Optimization: for R + 2 > (N + 1)/2, only p_ge[n+1] for n+1 >= R+2 matters, which is 1 if m = n+1 or more generally just snapshot when m <= N+1.
    for (int m = Mmax; m >= 2; --m) {
        for (int s = m; s <= Mmax; ++s) {
            p_ge[s] = safe_add(p_ge[s], p_ge[s - m]);
        }
        int R = m - 2;
        if (R <= N - 1) {
            u128 cR = c[R];
            for (int n = R + 1; n <= N; ++n) {
                res[n] = safe_add(res[n], safe_mul(cR, p_ge[n + 1]));
            }
        }
    }
    return res;
}

// Solver B: Independent O(N^3) direct complete DP + Euler's Divisor-Sum Recurrence:
//   M * p_{>=m}(M) = sum_{t=1..M} p_{>=m}(M - t) * sigma_{>=m}(t),
// where sigma_{>=m}(t) = sum_{d | t, d >= m} d.
// Note: when m > (N+1)/2, p_{>=m}(M) = 1 for all M in [m, N+1] (only single part M)!
static vector<u128> solve_B(int N) {
    vector<vector<u128>> dp(N + 1, vector<u128>(N + 2, 0));
    dp[0][0] = 1;
    for (int R = 0; R < N; ++R) {
        for (int k = 0; k <= R; ++k) {
            u128 cur = dp[R][k];
            if (cur == 0) continue;
            int hi = min(N - R, R + 1);
            for (int kp = max(1, k); kp <= hi; ++kp) {
                dp[R + kp][kp] = safe_add(dp[R + kp][kp], cur);
            }
        }
    }
    vector<u128> c(N + 1, 0);
    for (int R = 0; R <= N; ++R) {
        for (int k = 0; k <= R; ++k) c[R] = safe_add(c[R], dp[R][k]);
    }

    int Mmax = N + 1;
    // Precompute full sigma(t) = sum_{d|t} d for t = 1..Mmax
    vector<u64> sigma_all(Mmax + 1, 0);
    for (int d = 1; d <= Mmax; ++d)
        for (int t = d; t <= Mmax; t += d)
            sigma_all[t] += d;

    vector<u128> res(N + 1, 0);
    // Start with sigma_{>=2}(t) = sigma_all[t] - 1, then subtract d as m increments!
    vector<u64> sig_ge(Mmax + 1, 0);
    for (int t = 1; t <= Mmax; ++t) sig_ge[t] = sigma_all[t] - 1;

    int half_m = Mmax / 2;
    vector<u128> p(Mmax + 1, 0);
    for (int m = 2; m <= N + 1; ++m) {
        int R = m - 2;
        u128 cR = c[R];
        if (m > half_m) {
            // For any n+1 >= m > Mmax/2, n+1 < 2m so p_{>=m}(n+1) = 1 strictly!
            for (int n = max(R + 1, m - 1); n <= N; ++n) {
                res[n] = safe_add(res[n], cR);
            }
        } else {
            fill(p.begin(), p.end(), 0);
            p[0] = 1;
            for (int M = 1; M <= Mmax; ++M) {
                if (M < m) { p[M] = 0; continue; }
                u128 acc = 0;
                // Only non-zero p[M - t] is at M-t == 0 or M-t >= m!
                acc = safe_add(acc, sig_ge[M]); // t = M => p[0] * sig_ge[M]
                for (int u = m; u <= M - m; ++u) {
                    acc = safe_add(acc, safe_mul(p[u], (u128)sig_ge[M - u]));
                }
                assert(acc % (u128)M == 0);
                p[M] = acc / (u128)M;
            }
            for (int n = max(R + 1, m - 1); n <= N; ++n) {
                res[n] = safe_add(res[n], safe_mul(cR, p[n + 1]));
            }
        }
        // Remove multiples of m from sig_ge before advancing to m+1
        for (int t = m; t <= Mmax; t += m) sig_ge[t] -= m;
    }
    return res;
}

// Brute Force: Enumerate ALL integer partitions of 1..2*max_brute (proven bound Sum(M) <= 2n),
// compute subset-sum reachability directly, and count by greatest missing positive sum.
static vector<u64> brute_direct(int max_brute) {
    vector<u64> cnt(max_brute + 1, 0);
    vector<int> cur;
    int max_sum = 2 * max_brute;
    vector<uint8_t> reach(max_sum + 1, 0);

    auto check_and_record = [&](int tot_sum) {
        fill(reach.begin(), reach.begin() + tot_sum + 1, 0);
        reach[0] = 1;
        int cur_max = 0;
        for (int x : cur) {
            for (int s = cur_max; s >= 0; --s) {
                if (reach[s]) reach[s + x] = 1;
            }
            cur_max += x;
        }
        int g = 0;
        for (int s = tot_sum; s >= 1; --s) {
            if (!reach[s]) { g = s; break; }
        }
        if (g >= 1 && g <= max_brute) cnt[g]++;
    };

    auto dfs = [&](auto& self, int cur_sum, int min_x) -> void {
        if (cur_sum > 0) check_and_record(cur_sum);
        for (int x = min_x; x <= max_sum - cur_sum; ++x) {
            cur.push_back(x);
            self(self, cur_sum + x, x);
            cur.pop_back();
        }
    };
    dfs(dfs, 0, 1);
    return cnt;
}

int main() {
    auto t0 = chrono::high_resolution_clock::now();
    const int MAXN = 1000;

    auto resA = solve_A(MAXN);
    auto t1 = chrono::high_resolution_clock::now();

    auto resB = solve_B(MAXN);
    auto t2 = chrono::high_resolution_clock::now();

    // Verify OEIS match (n=1..11)
    for (int i = 0; i < (int)OEIS_A366127.size(); ++i) {
        assert(resA[i + 1] == OEIS_A366127[i]);
    }
    cout << "OEIS A366127 exact match: 11/11 OK\n";

    // Verify Solver A vs Solver B across ALL 1..1000
    for (int n = 1; n <= MAXN; ++n) {
        assert(resA[n] == resB[n]);
    }
    cout << "Solver A vs Solver B (Euler Divisor Recurrence): 1000/1000 exact agreement!\n";
    cout << "  Solver A time (n=1..1000): " << chrono::duration<double>(t1 - t0).count() << "s\n";
    cout << "  Solver B time (n=1..1000): " << chrono::duration<double>(t2 - t1).count() << "s\n";

    // Direct brute-force verification up to n=14 (Sum <= 28)
    auto bf = brute_direct(14);
    for (int n = 1; n <= 14; ++n) {
        assert(resA[n] == bf[n]);
    }
    cout << "Direct Subset-Sum Exhaustive Brute Force (n=1..14, Sum<=28): 14/14 OK\n";

    ofstream out("/home/antigravity/erdos_straus_lab/discoveries/a366127_results.txt");
    out << "# A366127 verified results (n=1.." << MAXN << ")\n";
    for (int n = 1; n <= MAXN; ++n) {
        out << n << " " << to_str128(resA[n]) << "\n";
    }
    out.close();
    cout << "a(11)=" << to_str128(resA[11]) << ", a(100)=" << to_str128(resA[100])
         << ", a(1000)=" << to_str128(resA[1000]) << "\n";
    return 0;
}
