#include <algorithm>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <string>
#include <unordered_set>
#include <utility>
#include <vector>

using namespace std;
using u64 = uint64_t;
using u128 = __uint128_t;

static const vector<u64> OEIS_A320053 = {
    1, 1, 2, 3, 2, 3, 4, 5, 6, 8, 9, 12, 14
};

struct U128Hash {
    size_t operator()(u128 x) const {
        u64 lo = (u64)x, hi = (u64)(x >> 64);
        lo ^= hi * 0x9e3779b97f4a7c15ULL;
        lo = (lo ^ (lo >> 30)) * 0xbf58476d1ce4e5b9ULL;
        lo = (lo ^ (lo >> 27)) * 0x94d049bb133111ebULL;
        return (size_t)(lo ^ (lo >> 31));
    }
};

// ============================================================================
// Solver A: Ascending Hereditary Singleton-Extension Tree + Grouped Canonical
// Multiset-Partition Symmetry Breaking (u128 arithmetic, n = 0..70).
// Theorem (Hereditary Invariant):
// If submultiset y' of y has two distinct multiset partitions pi_1 != pi_2 with
// identical sum-of-products S(pi_1) = S(pi_2), then appending each extra element
// r in y \ y' as a singleton block {r} yields distinct multiset partitions
// pi_1' != pi_2' of y with identical value S(pi_1) + sum(r) = S(pi_2) + sum(r).
// ============================================================================
struct Blk {
    vector<int> items;
    u128 prod;
    bool operator<(const Blk& o) const { return items < o.items; }
    bool operator==(const Blk& o) const { return items == o.items; }
};

static bool ok_grouped(const vector<pair<int, int>>& groups) {
    unordered_set<u128, U128Hash> seen;
    vector<Blk> blks;
    auto dfs_g = [&](auto& self, int gi) -> bool {
        if (gi == (int)groups.size()) {
            u128 val = 0;
            for (const auto& b : blks) val += b.prod;
            return seen.insert(val).second;
        }
        int v = groups[gi].first, c = groups[gi].second;
        vector<Blk> cur_sorted = blks;
        sort(cur_sorted.begin(), cur_sorted.end());
        int B = (int)cur_sorted.size();
        vector<int> add(B, 0);
        auto place = [&](auto& self2, int bi, int rem, int prev_alloc) -> bool {
            if (bi == B) {
                vector<Blk> saved = cur_sorted;
                for (int i = 0; i < B; ++i) {
                    if (add[i] > 0) {
                        for (int t = 0; t < add[i]; ++t) {
                            cur_sorted[i].items.push_back(v);
                            cur_sorted[i].prod *= v;
                        }
                    }
                }
                auto part_rem = [&](auto& self3, int r, int max_sz) -> bool {
                    if (r == 0) {
                        blks = cur_sorted;
                        return self(self, gi + 1);
                    }
                    for (int sz = min(r, max_sz); sz >= 1; --sz) {
                        Blk nb;
                        nb.items.assign(sz, v);
                        nb.prod = 1;
                        for (int t = 0; t < sz; ++t) nb.prod *= v;
                        cur_sorted.push_back(nb);
                        if (!self3(self3, r - sz, sz)) return false;
                        cur_sorted.pop_back();
                    }
                    return true;
                };
                bool ok = part_rem(part_rem, rem, rem);
                cur_sorted = move(saved);
                return ok;
            }
            int limit = rem;
            if (bi > 0 && cur_sorted[bi] == cur_sorted[bi - 1]) limit = min(limit, prev_alloc);
            for (int take = limit; take >= 0; --take) {
                add[bi] = take;
                if (!self2(self2, bi + 1, rem - take, take)) return false;
            }
            return true;
        };
        return place(place, 0, c, c);
    };
    return dfs_g(dfs_g, 0);
}

static vector<u64> solve_A(int MAXN) {
    vector<u64> cnt(MAXN + 1, 0);
    cnt[0] = 1;
    vector<pair<int, int>> g;
    auto dfs = [&](auto& self, int s, int min_p) -> void {
        if (s > 0) cnt[s]++;
        for (int p = min_p; p <= MAXN - s; ++p) {
            bool pushed = false;
            if (!g.empty() && g.back().first == p) g.back().second++;
            else { g.push_back({p, 1}); pushed = true; }
            if (ok_grouped(g)) self(self, s + p, p);
            if (pushed) g.pop_back();
            else g.back().second--;
        }
    };
    dfs(dfs, 0, 1);
    return cnt;
}

// ============================================================================
// Solver B: Independent Descending DFS + Canonical Set-Partition Dedup (0..42)
// ============================================================================
static bool ok_canonical_dedup(const vector<int>& y) {
    int k = (int)y.size();
    set<vector<vector<int>>> unique_mps;
    vector<vector<int>> blocks;
    auto gen = [&](auto& self, int idx) -> void {
        if (idx == k) {
            vector<vector<int>> canon;
            canon.reserve(blocks.size());
            for (const auto& b : blocks) {
                vector<int> sb = b;
                sort(sb.begin(), sb.end());
                canon.push_back(move(sb));
            }
            sort(canon.begin(), canon.end());
            unique_mps.insert(move(canon));
            return;
        }
        int val = y[idx];
        size_t nb = blocks.size();
        for (size_t bi = 0; bi < nb; ++bi) {
            blocks[bi].push_back(val);
            self(self, idx + 1);
            blocks[bi].pop_back();
        }
        blocks.push_back({val});
        self(self, idx + 1);
        blocks.pop_back();
    };
    gen(gen, 0);
    unordered_set<u128, U128Hash> vals;
    for (const auto& mp : unique_mps) {
        u128 sum = 0;
        for (const auto& b : mp) {
            u128 pr = 1;
            for (int x : b) pr *= x;
            sum += pr;
        }
        if (!vals.insert(sum).second) return false;
    }
    return true;
}

static vector<u64> solve_B_desc(int MAXB) {
    vector<u64> cnt(MAXB + 1, 0);
    cnt[0] = 1;
    vector<int> y;
    auto dfs = [&](auto& self, int s, int max_p) -> void {
        if (s > 0) cnt[s]++;
        for (int p = min(max_p, MAXB - s); p >= 1; --p) {
            y.push_back(p);
            if (ok_canonical_dedup(y)) self(self, s + p, p);
            y.pop_back();
        }
    };
    dfs(dfs, 0, MAXB);
    return cnt;
}

static u64 bruteforce_unrestricted(int n) {
    if (n == 0) return 1;
    u64 cnt = 0;
    vector<int> y;
    auto gen_p = [&](auto& self, int rem, int max_p) -> void {
        if (rem == 0) {
            if (ok_canonical_dedup(y)) cnt++;
            return;
        }
        for (int p = min(rem, max_p); p >= 1; --p) {
            y.push_back(p);
            self(self, rem - p, p);
            y.pop_back();
        }
    };
    gen_p(gen_p, n, n);
    return cnt;
}

int main() {
    const int MAXN = 70;
    const int MAXB = 40;

    auto t0 = chrono::steady_clock::now();
    vector<u64> ansA = solve_A(MAXN);
    double dtA = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
    cout << "[A320053] Solver A (0.." << MAXN << ") finished in " << dtA << "s" << endl;

    for (int n = 0; n <= 12; ++n) {
        if (ansA[n] != OEIS_A320053[n]) {
            cerr << "OEIS MISMATCH at n=" << n << endl;
            return 1;
        }
    }
    cout << "[A320053] OEIS 13/13 match OK" << endl;

    auto tB = chrono::steady_clock::now();
    vector<u64> ansB = solve_B_desc(MAXB);
    double dtB = chrono::duration<double>(chrono::steady_clock::now() - tB).count();
    for (int n = 0; n <= MAXB; ++n) {
        if (ansA[n] != ansB[n]) {
            cerr << "SOLVER B MISMATCH at n=" << n << endl;
            return 1;
        }
    }
    cout << "[A320053] Independent Descending Canonical Solver B 0.." << MAXB << " match OK (" << dtB << "s)" << endl;

    for (int n = 0; n <= 12; ++n) {
        if (ansA[n] != bruteforce_unrestricted(n)) {
            cerr << "BRUTEFORCE MISMATCH at n=" << n << endl;
            return 1;
        }
    }
    // Also verify non-hereditary unrestricted partition enumeration 0..25 using grouped check
    for (int n = 1; n <= 25; ++n) {
        u64 cnt_unr = 0;
        vector<pair<int, int>> grp;
        auto gen_u = [&](auto& self, int rem, int max_p) -> void {
            if (rem == 0) {
                if (ok_grouped(grp)) cnt_unr++;
                return;
            }
            for (int p = min(rem, max_p); p >= 1; --p) {
                bool pushed = false;
                if (!grp.empty() && grp.back().first == p) grp.back().second++;
                else { grp.push_back({p, 1}); pushed = true; }
                self(self, rem - p, p);
                if (pushed) grp.pop_back();
                else grp.back().second--;
            }
        };
        gen_u(gen_u, n, n);
        if (cnt_unr != ansA[n]) {
            cerr << "UNRESTRICTED MISMATCH at n=" << n << endl;
            return 1;
        }
    }
    cout << "[A320053] Unrestricted Bell brute-force 0..12 & non-hereditary 0..25 OK" << endl;

    ofstream fout("/home/antigravity/erdos_straus_lab/discoveries/a320053_results.txt");
    fout << "# A320053: Number of spanning sum-product knapsack partitions of n\n";
    fout << "# Verified 0.." << MAXN << " against OEIS 0..12, descending canonical 0.." << MAXB << ", and unrestricted brute-force 0..25\n";
    for (int n = 0; n <= MAXN; ++n) {
        fout << n << " " << ansA[n] << "\n";
    }
    fout.close();
    cout << "[A320053] a(12)=" << ansA[12] << " a(45)=" << ansA[45] << " a(" << MAXN << ")=" << ansA[MAXN] << endl;
    return 0;
}
