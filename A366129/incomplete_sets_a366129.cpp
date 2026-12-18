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
using i128 = __int128;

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

static const vector<u64> OEIS_A366129 = {
    1, 2, 2, 4, 4, 6, 7, 11, 11, 15,
    18, 23, 28, 36, 40, 50, 59, 70, 83, 101,
    118, 141, 166, 195, 227, 268, 306, 358, 414, 478,
    549, 640, 730, 846, 968, 1113, 1271, 1462, 1657, 1897,
    2154, 2451
};

// ============================================================================
// Theorem (Complement-Gap Bijection for Finite Sets — strict companion to A366127):
// A finite set S of distinct positive integers has greatest non-subset-sum n iff
// partitioning S around its least positive missing sum m = R + 1 gives:
//   A = S intersect {1..R} is complete strict of sum R,
//   B = S intersect {R+2..infty} is a strict partition of n + 1 with parts >= R + 2.
// Thus a(n) = sum_{R=0}^{n-1} c_strict(R) * q_{>=R+2}(n + 1).
// ============================================================================

// Solver A: O(N^2) prefix-sum strict complete DP + descending 0-1 min-part suffix DP.
static vector<u128> solve_A(int N) {
    vector<vector<u128>> dp(N + 1, vector<u128>(N + 2, 0));
    dp[0][0] = 1;
    for (int R = 0; R < N; ++R) {
        u128 pref = 0;
        int lim = min(N - R, R + 1);
        for (int kp = 1; kp <= lim; ++kp) {
            pref = safe_add(pref, dp[R][kp - 1]);
            dp[R + kp][kp] = safe_add(dp[R + kp][kp], pref);
        }
    }
    vector<u128> c(N + 1, 0);
    for (int R = 0; R <= N; ++R) {
        for (int k = 0; k <= N + 1; ++k) c[R] = safe_add(c[R], dp[R][k]);
    }

    int Mmax = N + 1;
    vector<u128> q_ge(Mmax + 1, 0);
    q_ge[0] = 1;
    vector<u128> res(N + 1, 0);

    for (int m = Mmax; m >= 2; --m) {
        for (int s = Mmax; s >= m; --s) {
            q_ge[s] = safe_add(q_ge[s], q_ge[s - m]);
        }
        int R = m - 2;
        if (R <= N - 1) {
            u128 cR = c[R];
            for (int n = R + 1; n <= N; ++n) {
                res[n] = safe_add(res[n], safe_mul(cR, q_ge[n + 1]));
            }
        }
    }
    return res;
}

// Solver B: Independent O(N^3) direct strict complete DP + Euler Alternating Divisor Identity:
//   M * q_{>=m}(M) = sum_{t=1..M} q_{>=m}(M - t) * sigma_alt_{>=m}(t),
// where sigma_alt_{>=m}(t) = sum_{d | t, d >= m} (-1)^(t/d - 1) * d.
static vector<u128> solve_B(int N) {
    vector<vector<u128>> dp(N + 1, vector<u128>(N + 2, 0));
    dp[0][0] = 1;
    for (int R = 0; R < N; ++R) {
        for (int k = 0; k <= R; ++k) {
            u128 cur = dp[R][k];
            if (cur == 0) continue;
            int hi = min(N - R, R + 1);
            for (int kp = k + 1; kp <= hi; ++kp) {
                dp[R + kp][kp] = safe_add(dp[R + kp][kp], cur);
            }
        }
    }
    vector<u128> c(N + 1, 0);
    for (int R = 0; R <= N; ++R) {
        for (int k = 0; k <= R; ++k) c[R] = safe_add(c[R], dp[R][k]);
    }

    int Mmax = N + 1;
    vector<int64_t> sig_alt(Mmax + 1, 0);
    for (int d = 2; d <= Mmax; ++d) {
        for (int t = d, r = 1; t <= Mmax; t += d, ++r) {
            sig_alt[t] += (r & 1) ? (int64_t)d : -(int64_t)d;
        }
    }

    vector<u128> res(N + 1, 0);
    int half_m = Mmax / 2;
    vector<u128> q(Mmax + 1, 0);

    for (int m = 2; m <= N + 1; ++m) {
        int R = m - 2;
        u128 cR = c[R];
        if (m > half_m) {
            for (int n = max(R + 1, m - 1); n <= N; ++n) {
                res[n] = safe_add(res[n], cR);
            }
        } else {
            fill(q.begin(), q.end(), 0);
            q[0] = 1;
            for (int M = 1; M <= Mmax; ++M) {
                if (M < m) { q[M] = 0; continue; }
                i128 acc = (i128)sig_alt[M];
                for (int u = m; u <= M - m; ++u) {
                    acc += (i128)q[u] * (i128)sig_alt[M - u];
                }
                assert(acc >= 0 && acc % M == 0);
                q[M] = (u128)(acc / M);
            }
            for (int n = max(R + 1, m - 1); n <= N; ++n) {
                res[n] = safe_add(res[n], safe_mul(cR, q[n + 1]));
            }
        }
        // Remove divisor d = m from sig_alt
        for (int t = m, r = 1; t <= Mmax; t += m, ++r) {
            sig_alt[t] -= (r & 1) ? (int64_t)m : -(int64_t)m;
        }
    }
    return res;
}

// Brute Force: Enumerate ALL strict finite sets with sum <= 2*max_brute (proven upper bound)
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
            self(self, cur_sum + x, x + 1);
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

    for (int i = 0; i < (int)OEIS_A366129.size(); ++i) {
        assert(resA[i + 1] == OEIS_A366129[i]);
    }
    cout << "OEIS A366129 exact match: 42/42 OK\n";

    for (int n = 1; n <= MAXN; ++n) {
        assert(resA[n] == resB[n]);
    }
    cout << "Solver A vs Solver B (Alternating Euler Divisor Recurrence): 1000/1000 exact agreement!\n";
    cout << "  Solver A time (n=1..1000): " << chrono::duration<double>(t1 - t0).count() << "s\n";
    cout << "  Solver B time (n=1..1000): " << chrono::duration<double>(t2 - t1).count() << "s\n";

    auto bf = brute_direct(18);
    for (int n = 1; n <= 18; ++n) {
        assert(resA[n] == bf[n]);
    }
    cout << "Direct Subset-Sum Exhaustive Brute Force (n=1..18, Sum<=36): 18/18 OK\n";

    ofstream out("/home/antigravity/erdos_straus_lab/discoveries/a366129_results.txt");
    out << "# A366129 verified results (n=1.." << MAXN << ")\n";
    for (int n = 1; n <= MAXN; ++n) {
        out << n << " " << to_str128(resA[n]) << "\n";
    }
    out.close();
    cout << "a(42)=" << to_str128(resA[42]) << ", a(100)=" << to_str128(resA[100])
         << ", a(1000)=" << to_str128(resA[1000]) << "\n";
    return 0;
}
