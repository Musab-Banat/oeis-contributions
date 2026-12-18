#include <algorithm>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <unordered_map>
#include <vector>

using namespace std;
using u64 = uint64_t;
using u128 = __uint128_t;

// OEIS A320423 published terms for n = 0..30 (Gus Wiseman / Alois P. Heinz / Christian Sievers)
static const vector<u128> OEIS_A320423 = {
    1, 1, 1, 2, 2, 8, 4, 28, 18, 120, 60, 888, 252, 5220, 1860, 22224, 9552,
    311088, 59616, 2473056, 565920, 13627008, 4051872, 235039392, 33805440,
    1932037632, 465239808, 20604487680, 4294865664, 386228795904ULL, 35413136640ULL
};

static string u128_str(u128 x) {
    if (x == 0) return "0";
    string s;
    while (x) {
        s.push_back((char)('0' + (int)(x % 10)));
        x /= 10;
    }
    reverse(s.begin(), s.end());
    return s;
}

struct CompactState {
    uint64_t b[48];
    uint8_t nb;
    uint8_t f1, f2;
    bool operator==(const CompactState& o) const {
        if (nb != o.nb || f1 != o.f1 || f2 != o.f2) return false;
        for (int i = 0; i < nb; ++i) if (b[i] != o.b[i]) return false;
        return true;
    }
};

struct CSHash {
    size_t operator()(const CompactState& s) const noexcept {
        u64 h = (u64)s.nb * 0x9e3779b97f4a7c15ULL ^ ((u64)s.f1 << 16) ^ ((u64)s.f2 << 32);
        for (int i = 0; i < s.nb; ++i) {
            u64 z = s.b[i] * 0x94d049bb133111ebULL;
            h ^= z ^ (z >> 31) ^ (h << 6) ^ (h >> 2);
        }
        return (size_t)h;
    }
};

// Shared prime-expiration frontier engine parameterized by ordering strategy:
// order_mode = 0: Greedy minimum-frontier growth heuristic (Solver A)
// order_mode = 1: Independent reverse/largest-closed priority ordering (Solver B)
static u128 solve_frontier_dp(int n, int order_mode) {
    if (n == 0) return 1;
    vector<int> primes;
    for (int x = 2; x <= n / 2; ++x) {
        bool ok = true;
        for (int p : primes) if (p * p > x) break; else if (x % p == 0) { ok = false; break; }
        if (ok) primes.push_back(x);
    }
    int P = (int)primes.size();
    assert(P <= 63);

    vector<u64> items;
    int univ_gt1 = 0;
    for (int x = 2; x <= n; ++x) {
        u64 m = 0;
        for (int i = 0; i < P; ++i) if (x % primes[i] == 0) m |= (1ULL << i);
        if (m == 0) ++univ_gt1;
        else items.push_back(m);
    }

    int m = (int)items.size();
    vector<u64> ordered;
    vector<bool> used(m, false);
    vector<int> rem_cnt(P, 0);
    for (u64 mm : items) for (int i = 0; i < P; ++i) if ((mm >> i) & 1ULL) rem_cnt[i]++;
    u64 active_bits = 0;

    if (order_mode == 0) {
        for (int step = 0; step < m; ++step) {
            int best_idx = -1, best_score = 1000000000;
            for (int i = 0; i < m; ++i) {
                if (used[i]) continue;
                u64 im = items[i];
                int opened = __builtin_popcountll(im & ~active_bits);
                int closed = 0;
                for (int b = 0; b < P; ++b) {
                    if (((im >> b) & 1ULL) && rem_cnt[b] == 1 && (((active_bits | im) >> b) & 1ULL)) ++closed;
                }
                int hb = 63 - __builtin_clzll(im);
                int sc = (opened - closed) * 1000 + opened * 10 - hb;
                if (sc < best_score) { best_score = sc; best_idx = i; }
            }
            used[best_idx] = true;
            u64 chosen = items[best_idx];
            ordered.push_back(chosen);
            active_bits |= chosen;
            for (int b = 0; b < P; ++b) if ((chosen >> b) & 1ULL) {
                rem_cnt[b]--;
                if (rem_cnt[b] == 0) active_bits &= ~(1ULL << b);
            }
        }
    } else {
        // Independent Strategy B:
        // Iterate from LARGEST remaining prime bucket DOWN to smallest (closing larger primes completely first,
        // breaking ties toward LOWEST active bit and LARGEST bitmask population).
        for (int step = 0; step < m; ++step) {
            int best_idx = -1, best_score = 1000000000;
            for (int i = m - 1; i >= 0; --i) {
                if (used[i]) continue;
                u64 im = items[i];
                int opened = __builtin_popcountll(im & ~active_bits);
                int closed = 0;
                for (int b = 0; b < P; ++b) {
                    if (((im >> b) & 1ULL) && rem_cnt[b] == 1 && (((active_bits | im) >> b) & 1ULL)) ++closed;
                }
                int lb = __builtin_ctzll(im);
                int sc = opened * 200 - closed * 900 + lb * 5 - __builtin_popcountll(im);
                if (sc < best_score) { best_score = sc; best_idx = i; }
            }
            used[best_idx] = true;
            u64 chosen = items[best_idx];
            ordered.push_back(chosen);
            active_bits |= chosen;
            for (int b = 0; b < P; ++b) if ((chosen >> b) & 1ULL) {
                rem_cnt[b]--;
                if (rem_cnt[b] == 0) active_bits &= ~(1ULL << b);
            }
        }
    }

    items.swap(ordered);
    vector<u64> fut(m + 1, 0);
    for (int i = m - 1; i >= 0; --i) fut[i] = fut[i + 1] | items[i];

    unordered_map<CompactState, u128, CSHash> dp;
    CompactState init{};
    dp[init] = 1;

    auto push_state = [](unordered_map<CompactState, u128, CSHash>& ndp, const uint64_t* raw, int len,
                         uint8_t nf1, uint8_t nf2, u64 keep, u128 w) {
        CompactState ns{};
        ns.f1 = nf1;
        ns.f2 = nf2;
        int out_n = 0;
        for (int idx = 0; idx < len; ++idx) {
            u64 bm = (raw[idx] >> 1) & keep;
            int mul = (int)(raw[idx] & 1ULL);
            if (bm == 0) {
                if (mul) ns.f2++; else ns.f1++;
            } else {
                assert(out_n < 47);
                u64 val = (bm << 1) | (u64)mul;
                int p = out_n;
                while (p > 0 && ns.b[p - 1] > val) { ns.b[p] = ns.b[p - 1]; --p; }
                ns.b[p] = val;
                ++out_n;
            }
        }
        ns.nb = (uint8_t)out_n;
        u128& slot = ndp[ns];
        assert(slot <= (~(u128)0) - w);
        slot += w;
    };

    for (int i = 0; i < m; ++i) {
        u64 im = items[i];
        u64 keep = fut[i + 1];
        unordered_map<CompactState, u128, CSHash> ndp;
        ndp.reserve(dp.size() * 4 + 16);
        uint64_t buf[49];
        for (const auto& [st, w] : dp) {
            int nb = st.nb;
            for (int j = 0; j < nb; ++j) buf[j] = st.b[j];
            // 1. Start a new size-1 block
            buf[nb] = (im << 1) | 0ULL;
            push_state(ndp, buf, nb + 1, st.f1, st.f2, keep, w);
            // 2. Join any finished size-1 block (becomes size >= 2)
            if (st.f1 > 0) {
                buf[nb] = (im << 1) | 1ULL;
                push_state(ndp, buf, nb + 1, st.f1 - 1, st.f2, keep, w * st.f1);
            }
            // 3. Join any finished size>=2 block
            if (st.f2 > 0) {
                buf[nb] = (im << 1) | 1ULL;
                push_state(ndp, buf, nb + 1, st.f1, st.f2 - 1, keep, w * st.f2);
            }
            // 4. Join an active block whose active primes are disjoint from im
            for (int j = 0; j < nb; ++j) {
                u64 bm = st.b[j] >> 1;
                if ((bm & im) == 0) {
                    u64 oldv = buf[j];
                    buf[j] = ((bm | im) << 1) | 1ULL;
                    push_state(ndp, buf, nb, st.f1, st.f2, keep, w);
                    buf[j] = oldv;
                }
            }
        }
        dp.swap(ndp);
    }

    map<pair<int, int>, u128> cur;
    for (const auto& [st, w] : dp) cur[{st.f1, st.f2}] += w;
    for (int u = 0; u < univ_gt1; ++u) {
        map<pair<int, int>, u128> nc;
        for (const auto& [kp, w] : cur) {
            int f1 = kp.first, f2 = kp.second;
            nc[{f1 + 1, f2}] += w;
            if (f1 > 0) nc[{f1 - 1, f2 + 1}] += w * f1;
            if (f2 > 0) nc[{f1, f2}] += w * f2;
        }
        cur.swap(nc);
    }

    // Finally insert item {1}: valid singleton block by itself, or joins ANY existing valid block
    // (including promoting one size-1 block into valid size-2!).
    u128 ans = 0;
    for (const auto& [kp, w] : cur) {
        if (kp.first == 0) ans += w * (u128)(1 + kp.second);
        else if (kp.first == 1) ans += w;
    }
    return ans;
}

// Completely independent direct recursive set-partition brute force using raw std::gcd
static u128 brute_set_partitions(int n) {
    if (n == 0) return 1;
    vector<vector<int>> blocks;
    u128 ans = 0;
    auto dfs = [&](auto& self, int x) -> void {
        if (x > n) {
            for (const auto& b : blocks) {
                if (b.size() == 1 && b[0] != 1) return;
            }
            ++ans;
            return;
        }
        size_t nb = blocks.size();
        for (size_t bi = 0; bi < nb; ++bi) {
            bool ok = true;
            for (int y : blocks[bi]) if (std::gcd(x, y) != 1) { ok = false; break; }
            if (ok) {
                blocks[bi].push_back(x);
                self(self, x + 1);
                blocks[bi].pop_back();
            }
        }
        blocks.push_back({x});
        self(self, x + 1);
        blocks.pop_back();
    };
    dfs(dfs, 1);
    return ans;
}

int main() {
    const int MAX_N = 47;
    const string out_path = "/home/antigravity/erdos_straus_lab/discoveries/a320423_results.txt";
    ofstream fout(out_path);
    assert(fout.is_open());

    auto ts = chrono::steady_clock::now();
    for (int n = 0; n <= MAX_N; ++n) {
        auto t0 = chrono::steady_clock::now();
        u128 a = solve_frontier_dp(n, 0);
        u128 b = solve_frontier_dp(n, 1);
        assert(a == b);
        if (n <= 10) {
            u128 bf = brute_set_partitions(n);
            assert(a == bf);
        }
        if (n < (int)OEIS_A320423.size()) {
            assert(a == OEIS_A320423[n]);
        }
        fout << n << " " << u128_str(a) << "\n";
        double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
        double tot = chrono::duration<double>(chrono::steady_clock::now() - ts).count();
        if (n <= 12 || n % 5 == 0 || n >= 40) {
            cout << "A320423(" << n << ") = " << u128_str(a) << "  [dt=" << dt << "s, tot=" << tot << "s]\n" << flush;
        }
    }
    fout.close();
    double tot = chrono::duration<double>(chrono::steady_clock::now() - ts).count();
    cout << "DONE A320423 n=0.." << MAX_N << " dual-verified in " << tot << "s -> " << out_path << "\n";
    return 0;
}
