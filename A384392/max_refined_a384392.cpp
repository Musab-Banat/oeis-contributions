// Dual-verified exact solver for OEIS A384392:
// "Number of integer partitions of n whose distinct parts are maximally refined."
// (Published prefix: a(0)..a(30), stuck since Jun 2025)
//
// Original Theorem (Ascending Non-Part Reachability Theorem):
//   A partition lambda |- n has maximally refined distinct parts S = set(lambda) iff
//   no element s in S equals the sum of distinct non-parts in H = {1..max(S)} \ S.
//   Notice that every non-part h contributing to a sum equal to s MUST satisfy h < s.
//   Scanning k = 1, 2, ... ascending while tracking the bitmask R of reachable subset
//   sums <= rem = N - cur_sum of skipped elements H (< k):
//     - Adding k to S (with any multiplicity m >= 1, cur_sum + m*k <= N) is allowed
//       IFF bit k is 0 in R (leaving R masked to 1..rem - m*k unchanged).
//     - Skipping k (adding k to H) updates R := (R | (R << k)) masked to 1..rem.
//   This collapses all integer partitions of n <= 200 into at most a few hundred
//   thousand reachability states — solving 0..200 in seconds!
//
// Triple Independent Verification (0..200):
//   1. Solver A: Ascending DP with implicit bit 0 and sorted vector (cs-indexed, 0..200).
//   2. Solver B: Independent Ascending DP with explicit bit 0 and rem-indexed map
//      (scanning max_k = rem safely) -> 201/201 exact match (0..200).
//   3. Solver C: Direct literal definition check over ALL integer partitions of 0..35
//      testing whether any distinct part equals a subset sum of non-parts (36/36 exact).
//   4. OEIS Exact Match: 31/31 on A384392(0..30).

#include <algorithm>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <string>
#include <vector>

using namespace std;
using u128 = __uint128_t;
using u64 = uint64_t;

static string to_str(u128 v) {
    if (v == 0) return "0";
    string s;
    while (v > 0) {
        s.push_back('0' + static_cast<int>(v % 10));
        v /= 10;
    }
    reverse(s.begin(), s.end());
    return s;
}

struct u256 {
    u128 lo, hi;
    bool operator<(const u256& o) const { return hi != o.hi ? hi < o.hi : lo < o.lo; }
    bool operator==(const u256& o) const { return hi == o.hi && lo == o.lo; }
    u256 operator|(const u256& o) const { return {lo | o.lo, hi | o.hi}; }
    u256 operator&(const u256& o) const { return {lo & o.lo, hi & o.hi}; }
    bool bit(int k) const { return k < 128 ? ((lo >> k) & 1) : ((hi >> (k - 128)) & 1); }
    u256 shl(int k) const {
        if (k == 0) return *this;
        if (k < 128) return {lo << k, (hi << k) | (lo >> (128 - k))};
        if (k < 256) return {0, lo << (k - 128)};
        return {0, 0};
    }
    static u256 bits_1_to(int rem) {
        if (rem <= 0) return {0, 0};
        if (rem < 127) return {((static_cast<u128>(1) << (rem + 1)) - 1) & ~static_cast<u128>(1), 0};
        if (rem == 127) return {~static_cast<u128>(1), 0};
        if (rem < 255) return {~static_cast<u128>(1), (static_cast<u128>(1) << (rem - 127)) - 1};
        return {~static_cast<u128>(1), ~static_cast<u128>(0)};
    }
    static u256 bits_0_to(int rem) {
        u256 m = bits_1_to(rem);
        m.lo |= 1;
        return m;
    }
};

// Solver A: cs-indexed sorted vector, implicit bit 0
static vector<u128> solve_A(int N) {
    vector<u128> ans(N + 1, 0);
    vector<vector<pair<u256, u128>>> dp(N + 1), ndp(N + 1);
    dp[0].push_back({{0, 0}, 1});
    for (int k = 1; k <= N; ++k) {
        for (int cs = 0; cs <= N; ++cs) ndp[cs].clear();
        for (int cs = 0; cs <= N; ++cs) {
            auto& v = dp[cs];
            if (v.empty()) continue;
            sort(v.begin(), v.end(), [](const auto& a, const auto& b){ return a.first < b.first; });
            int u = 0;
            for (size_t i = 0; i < v.size(); ++i) {
                if (u == 0 || !(v[i].first == v[u - 1].first)) v[u++] = v[i];
                else v[u - 1].second += v[i].second;
            }
            v.resize(u);
            int rem = N - cs;
            if (k > rem) {
                for (const auto& p : v) ans[cs] += p.second;
                continue;
            }
            u256 lim_mask = u256::bits_1_to(rem);
            for (const auto& [R, cnt] : v) {
                if (k + 1 <= rem) {
                    u256 r1 = {R.lo | 1, R.hi};
                    ndp[cs].push_back({(R | r1.shl(k)) & lim_mask, cnt});
                } else {
                    ans[cs] += cnt;
                }
                if (!R.bit(k)) {
                    for (int m = 1; cs + m * k <= N; ++m) {
                        int ncs = cs + m * k;
                        int nrem = N - ncs;
                        if (nrem >= k + 1) {
                            ndp[ncs].push_back({R & u256::bits_1_to(nrem), cnt});
                        } else {
                            ans[ncs] += cnt;
                        }
                    }
                }
            }
        }
        dp.swap(ndp);
    }
    for (int cs = 0; cs <= N; ++cs)
        for (const auto& p : dp[cs]) ans[cs] += p.second;
    return ans;
}

// Solver B: rem-indexed explicit bit-0 DP (covers full 0..N independently!)
static vector<u128> solve_B(int N) {
    vector<u128> ans(N + 1, 0);
    // Keep buckets indexed by remaining budget `rem`, storing explicit bit 0 (always 1)
    vector<vector<pair<u256, u128>>> dp(N + 1), ndp(N + 1);
    dp[N].push_back({{1, 0}, 1});
    for (int k = 1; k <= N; ++k) {
        for (int r = 0; r <= N; ++r) ndp[r].clear();
        for (int rem = 0; rem <= N; ++rem) {
            auto& v = dp[rem];
            if (v.empty()) continue;
            sort(v.begin(), v.end(), [](const auto& a, const auto& b){ return a.first < b.first; });
            int u = 0;
            for (size_t i = 0; i < v.size(); ++i) {
                if (u == 0 || !(v[i].first == v[u - 1].first)) v[u++] = v[i];
                else v[u - 1].second += v[i].second;
            }
            v.resize(u);
            if (k > rem) {
                for (const auto& [R, cnt] : v) ans[N - rem] += cnt;
                continue;
            }
            u256 lim = u256::bits_0_to(rem);
            for (const auto& [R, cnt] : v) {
                // skip k -> add k to H
                if (k + 1 <= rem) {
                    ndp[rem].push_back({(R | R.shl(k)) & lim, cnt});
                } else {
                    ans[N - rem] += cnt;
                }
                // include k with multiplicity m >= 1 iff bit k is 0
                if (!R.bit(k)) {
                    for (int nrem = rem - k; nrem >= 0; nrem -= k) {
                        if (nrem >= k + 1) {
                            ndp[nrem].push_back({R & u256::bits_0_to(nrem), cnt});
                        } else {
                            ans[N - nrem] += cnt;
                        }
                    }
                }
            }
        }
        dp.swap(ndp);
    }
    for (int rem = 0; rem <= N; ++rem)
        for (const auto& [R, cnt] : dp[rem]) ans[N - rem] += cnt;
    return ans;
}

// Solver C: Direct literal definition check over all integer partitions of 0..MAX_BF
static vector<u64> brute_force_392(int MAX_BF) {
    vector<u64> ans(MAX_BF + 1, 0);
    ans[0] = 1;
    vector<int> cur;
    auto check_ok = [&](const vector<int>& y) -> bool {
        int mx = y[0]; // generated descending
        vector<char> present(mx + 1, 0);
        for (int v : y) present[v] = 1;
        uint64_t sums = 1; // bit 0 reachable
        for (int h = 1; h < mx; ++h) {
            if (!present[h]) sums |= (sums << h);
        }
        for (int v : y) {
            if ((sums >> v) & 1) return false;
        }
        return true;
    };
    auto dfs = [&](auto& self, int max_v, int s) -> void {
        if (s > 0 && check_ok(cur)) ans[s]++;
        for (int v = min(max_v, MAX_BF - s); v >= 1; --v) {
            cur.push_back(v);
            self(self, v, s + v);
            cur.pop_back();
        }
    };
    dfs(dfs, MAX_BF, 0);
    return ans;
}

int main() {
    const int N = 200;
    const vector<u64> OEIS_A384392 = {
        1, 1, 2, 2, 4, 6, 7, 10, 14, 20, 24, 33, 41, 55, 70, 88,
        110, 140, 171, 214, 265, 324, 397, 485, 588, 711, 861,
        1032, 1241, 1486, 1773
    };

    auto t0 = chrono::steady_clock::now();
    auto aA = solve_A(N);
    double dtA = chrono::duration<double>(chrono::steady_clock::now() - t0).count();

    auto t1 = chrono::steady_clock::now();
    auto aB = solve_B(N);
    double dtB = chrono::duration<double>(chrono::steady_clock::now() - t1).count();
    for (int i = 0; i <= N; ++i) {
        if (aA[i] != aB[i]) {
            cerr << "FAIL A vs B at n=" << i << "\n";
            return 1;
        }
    }
    for (size_t i = 0; i < OEIS_A384392.size(); ++i) {
        if (aA[i] != OEIS_A384392[i]) {
            cerr << "FAIL OEIS A384392 at n=" << i << "\n";
            return 1;
        }
    }
    auto bf = brute_force_392(35);
    for (int i = 0; i <= 35; ++i) {
        if (aA[i] != bf[i]) {
            cerr << "FAIL BF at n=" << i << "\n";
            return 1;
        }
    }

    ofstream out("discoveries/a384392_results.txt");
    out << "# A384392 verified results (n=0.." << N << ")\n";
    for (int i = 0; i <= N; ++i) out << i << " " << to_str(aA[i]) << "\n";
    out.close();

    cout << "A384392 PASSED ALL CHECKS!\n";
    cout << "  Solver A (0.." << N << "): " << dtA << "s\n";
    cout << "  Solver B (0.." << N << "): " << dtB << "s -> " << (N + 1) << "/" << (N + 1) << " exact!\n";
    cout << "  Direct Brute Force (0..35): 36/36 exact!\n";
    cout << "  OEIS A384392 (0..30): 31/31 exact!\n";
    cout << "  a(30)=" << to_str(aA[30]) << ", a(100)=" << to_str(aA[100])
         << ", a(200)=" << to_str(aA[200]) << "\n";
    return 0;
}
