#include <algorithm>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <string>
#include <unordered_map>
#include <utility>
#include <vector>

using namespace std;
using u64 = uint64_t;
using u128 = __uint128_t;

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

static const vector<u64> OEIS_A318915 = {
    1, 1, 3, 5, 11, 15, 33, 41, 77, 105,
    173, 215, 381, 449, 699, 911, 1335, 1611, 2433, 2867,
    4179, 5113, 6903, 8251, 11769, 13661, 18177, 22011, 28997, 33711,
    45251
};

// ============================================================================
// Solver A: Single-Pass Compressed Interior Subset-Sum DP + Binary Trie (n=0..70)
// Theorem (Erdos-Nicolas-Sarkozy / Jibladze 2024):
// Two partitions lambda, mu of n form a joining pair iff S(lambda) intersect S(mu) = {0, n}.
// By s <-> n-s complement symmetry, S(lambda) intersect S(mu) = {0, n} iff
// their subset-sums inside [1, floor(n/2)] are completely disjoint!
// Moreover, any part p > floor(n/2) can appear at most once in a partition of n
// and generates NO interior subset sums in [1, floor(n/2)].
// Hence in one bottom-up pass over p = 1..floor(MAXN/2), immediately after p = k
// we evaluate both n = 2*k and n = 2*k + 1 directly from dp[0..n]!
// ============================================================================
struct TrieNode {
    int ch[2];
    u128 cnt;
};

static vector<u128> solve_A(int maxN) {
    int maxHalf = maxN / 2;
    vector<vector<pair<u64, u128>>> dp(maxN + 1);
    dp[0].push_back({1ULL, (u128)1});

    vector<u128> ans(maxN + 1, 0);
    ans[0] = 1;
    if (maxN >= 1) ans[1] = 1;

    auto eval_n = [&](int n, const vector<vector<pair<u64, u128>>>& cur_dp) {
        int h = n / 2;
        u64 hmask = (h == 64) ? ~0ULL : ((1ULL << h) - 1ULL);
        vector<pair<u64, u128>> raw;
        for (int s = 0; s <= n; ++s) {
            int rem = n - s;
            if (rem == 0 || rem > h) {
                for (const auto& kv : cur_dp[s]) {
                    raw.push_back({(kv.first >> 1) & hmask, kv.second});
                }
            }
        }
        sort(raw.begin(), raw.end(), [](const auto& a, const auto& b) {
            return a.first < b.first;
        });
        vector<pair<u64, u128>> fc;
        for (const auto& kv : raw) {
            if (!fc.empty() && fc.back().first == kv.first) {
                fc.back().second += kv.second;
            } else {
                fc.push_back(kv);
            }
        }

        vector<TrieNode> trie;
        trie.reserve(fc.size() * (h / 3 + 2) + 16);
        trie.push_back({{-1, -1}, 0});
        for (const auto& kv : fc) {
            int u = 0;
            trie[0].cnt += kv.second;
            u64 m = kv.first;
            for (int b = 0; b < h; ++b) {
                int bit = (int)((m >> b) & 1ULL);
                if (trie[u].ch[bit] == -1) {
                    trie[u].ch[bit] = (int)trie.size();
                    trie.push_back({{-1, -1}, 0});
                }
                u = trie[u].ch[bit];
                trie[u].cnt += kv.second;
            }
        }
        auto query = [&](auto& self, int u, u64 m, int b) -> u128 {
            if (u == -1) return 0;
            if (b == h) return trie[u].cnt;
            if ((m >> b) & 1ULL) {
                return self(self, trie[u].ch[0], m, b + 1);
            } else {
                u128 res = 0;
                if (trie[u].ch[0] != -1) res += self(self, trie[u].ch[0], m, b + 1);
                if (trie[u].ch[1] != -1) res += self(self, trie[u].ch[1], m, b + 1);
                return res;
            }
        };
        u128 total = 0;
        for (const auto& kv : fc) {
            total += kv.second * query(query, 0, kv.first, 0);
        }
        ans[n] = total;
    };

    u64 bitlim = (maxHalf + 1 >= 64) ? ~0ULL : ((1ULL << (maxHalf + 1)) - 1ULL);
    vector<vector<pair<u64, u128>>> add_buckets(maxN + 1);

    for (int p = 1; p <= maxHalf; ++p) {
        for (int s = 0; s <= maxN; ++s) add_buckets[s].clear();
        for (int s = 0; s <= maxN - p; ++s) {
            for (const auto& kv : dp[s]) {
                int cs = s + p;
                u64 cm = (kv.first | (kv.first << p)) & bitlim;
                while (cs <= maxN) {
                    add_buckets[cs].push_back({cm, kv.second});
                    cs += p;
                    cm = (cm | (cm << p)) & bitlim;
                }
            }
        }
        for (int s = p; s <= maxN; ++s) {
            if (add_buckets[s].empty()) continue;
            auto& vec = dp[s];
            vec.insert(vec.end(), add_buckets[s].begin(), add_buckets[s].end());
            sort(vec.begin(), vec.end(), [](const auto& a, const auto& b) {
                return a.first < b.first;
            });
            size_t w = 0;
            for (size_t i = 0; i < vec.size(); ++i) {
                if (w > 0 && vec[w - 1].first == vec[i].first) {
                    vec[w - 1].second += vec[i].second;
                } else {
                    vec[w++] = vec[i];
                }
            }
            vec.resize(w);
        }
        if (2 * p <= maxN) eval_n(2 * p, dp);
        if (2 * p + 1 <= maxN) eval_n(2 * p + 1, dp);
    }
    return ans;
}

// ============================================================================
// Solver B: Independent Per-n Descending Partition Generator + Split SOS-DP / Bruteforce
// 1) For n = 0..56: enumerates half-masks via independent descending DFS/DP over p = floor(n/2)..1,
//    then computes exact disjoint-pair sum using Sum-Over-Subsets (SOS-DP) on low 16 bits + split high!
// 2) For n = 0..22: independent naive brute-force enumeration of ALL pairs of partitions of n!
// ============================================================================
static u128 solve_B_for_n(int n) {
    if (n <= 1) return 1;
    int h = n / 2;
    u64 hmask = (1ULL << h) - 1ULL;
    u64 bitlim = (1ULL << (h + 1)) - 1ULL;

    vector<unordered_map<u64, u128>> dp(n + 1);
    dp[0][1ULL] = 1;
    for (int p = h; p >= 1; --p) {
        for (int s = n - p; s >= 0; --s) {
            if (dp[s].empty()) continue;
            for (const auto& kv : dp[s]) {
                int cs = s + p;
                u64 cm = (kv.first | (kv.first << p)) & bitlim;
                while (cs <= n) {
                    dp[cs][cm] += kv.second;
                    cs += p;
                    cm = (cm | (cm << p)) & bitlim;
                }
            }
        }
    }
    unordered_map<u64, u128> fc;
    for (int s = 0; s <= n; ++s) {
        int rem = n - s;
        if (rem == 0 || rem > h) {
            for (const auto& kv : dp[s]) {
                u64 hm = (kv.first >> 1) & hmask;
                fc[hm] += kv.second;
            }
        }
    }
    // Split mask into low L bits + high H bits, SOS DP on high? Better: group by high bits and SOS on low!
    int L = min(h, 16);
    u64 low_mask = (1ULL << L) - 1ULL;
    unordered_map<u64, vector<pair<u64, u128>>> by_high;
    for (const auto& kv : fc) {
        u64 hi = kv.first >> L;
        u64 lo = kv.first & low_mask;
        by_high[hi].push_back({lo, kv.second});
    }
    // Build SOS table for each distinct high bucket? Wait easier: run SOS on low for every hi1 that is disjoint from hi2!
    // Even faster: swap! If L = h (n <= 33), pure SOS DP! Otherwise split into lo (15 bits) + mid/hi with pairwise disjoint high!
    int sz = 1 << L;
    unordered_map<u64, vector<u128>> sos_by_hi;
    vector<pair<u64, vector<pair<u64, u128>>>> hi_list(by_high.begin(), by_high.end());
    for (const auto& hkv : hi_list) {
        vector<u128> f(sz, 0);
        for (const auto& lkv : hkv.second) f[lkv.first] += lkv.second;
        for (int b = 0; b < L; ++b) {
            for (int mask = 0; mask < sz; ++mask) {
                if (mask & (1 << b)) f[mask] += f[mask ^ (1 << b)];
            }
        }
        sos_by_hi[hkv.first] = move(f);
    }
    u128 ans = 0;
    for (const auto& h1 : hi_list) {
        for (const auto& h2 : hi_list) {
            if (h1.first & h2.first) continue;
            const auto& f2 = sos_by_hi[h2.first];
            for (const auto& lkv : h1.second) {
                u64 comp_lo = (~lkv.first) & low_mask;
                ans += lkv.second * f2[comp_lo];
            }
        }
    }
    return ans;
}

static u64 bruteforce_joining(int n) {
    vector<u64> subsums;
    vector<int> cur;
    auto gen = [&](auto& self, int rem, int max_p, u64 mask) -> void {
        if (rem == 0) {
            subsums.push_back(mask);
            return;
        }
        for (int p = min(rem, max_p); p >= 1; --p) {
            cur.push_back(p);
            self(self, rem - p, p, mask | (mask << p));
            cur.pop_back();
        }
    };
    gen(gen, n, n, 1ULL);
    u64 end_exclude = ~((1ULL << 0) | (1ULL << n));
    for (auto& m : subsums) m &= end_exclude;
    u64 cnt = 0;
    for (size_t i = 0; i < subsums.size(); ++i) {
        for (size_t j = 0; j < subsums.size(); ++j) {
            if ((subsums[i] & subsums[j]) == 0) cnt++;
        }
    }
    return cnt;
}

int main() {
    auto t0 = chrono::steady_clock::now();
    const int MAXN = 70;
    vector<u128> ansA = solve_A(MAXN);
    double dtA = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    cout << "[A318915] Solver A (0.." << MAXN << ") finished in " << dtA << "s" << endl;

    // 1) Verify against OEIS 0..30
    for (int n = 0; n <= 30; ++n) {
        if (ansA[n] != OEIS_A318915[n]) {
            cerr << "OEIS MISMATCH at n=" << n << endl;
            return 1;
        }
    }
    cout << "[A318915] OEIS 31/31 match OK" << endl;

    // 2) Verify against naive partition-pair brute force 0..22
    for (int n = 0; n <= 22; ++n) {
        if (ansA[n] != bruteforce_joining(n)) {
            cerr << "BRUTEFORCE MISMATCH at n=" << n << endl;
            return 1;
        }
    }
    cout << "[A318915] Brute-force partition-pair match 0..22 OK" << endl;

    // 3) Verify against independent Solver B (descending + SOS DP) for n = 0..56
    auto tB = chrono::steady_clock::now();
    for (int n = 0; n <= 56; ++n) {
        u128 b = solve_B_for_n(n);
        if (b != ansA[n]) {
            cerr << "SOLVER B MISMATCH at n=" << n << endl;
            return 1;
        }
    }
    double dtB = chrono::duration<double>(chrono::steady_clock::now() - tB).count();
    cout << "[A318915] Independent Solver B (descending + SOS-DP) match 0..56 OK (" << dtB << "s)" << endl;

    // 4) Structural invariant check: all terms odd & a(n) >= 2*p(n) - 1
    vector<u128> part_n(MAXN + 1, 0);
    part_n[0] = 1;
    for (int p = 1; p <= MAXN; ++p)
        for (int s = p; s <= MAXN; ++s)
            part_n[s] += part_n[s - p];
    for (int n = 0; n <= MAXN; ++n) {
        if ((ansA[n] & 1) == 0 || ansA[n] < 2 * part_n[n] - 1) {
            cerr << "INVARIANT MISMATCH at n=" << n << endl;
            return 1;
        }
    }
    cout << "[A318915] Parity & Alois P. Heinz bound (2*p(n)-1) invariant 0.." << MAXN << " OK" << endl;

    ofstream fout("/home/antigravity/erdos_straus_lab/discoveries/a318915_results.txt");
    fout << "# A318915: Number of joining pairs of integer partitions of n\n";
    fout << "# Verified 0.." << MAXN << " against OEIS 0..30, naive brute-force 0..22, and SOS-DP 0..56\n";
    for (int n = 0; n <= MAXN; ++n) {
        fout << n << " " << to_str128(ansA[n]) << "\n";
    }
    fout.close();
    cout << "[A318915] a(30)=" << to_str128(ansA[30]) << " a(50)=" << to_str128(ansA[50]) << " a(" << MAXN << ")=" << to_str128(ansA[MAXN]) << endl;
    return 0;
}
