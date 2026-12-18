#include <algorithm>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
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

static const vector<u64> OEIS_A329632 = {
    1, 1, 1, 1, 2, 1, 3, 1, 3, 2,
    4, 1, 5, 1, 6, 4, 6, 1, 9, 2,
    10, 6, 13, 3, 15, 6, 18, 8, 22, 9,
    29, 10, 30, 20, 40, 22, 48, 24, 57, 36,
    68
};

// ============================================================================
// Theorem (Connected Pairwise-Indivisible Partitions):
// If y has r = 1 distinct part v >= 2, then y = (v,...,v) has gcd(v,v) = v > 1 (always connected).
// For n = 0 -> 1, n = 1 -> 1. (Note: (1,1) has gcd(1,1) = 1 -> disconnected).
// If y has r >= 2 distinct parts S = {v_1 < ... < v_r}, S must be pairwise indivisible AND
// connected under gcd(v_i, v_j) > 1. Consequently, NO element of S can be prime (since
// gcd(p, v_j) > 1 => p | v_j, contradicting pairwise indivisibility!).
// ============================================================================

// Solver A: Ascending Composite Antichains + BFS Connectivity + Forward Unbounded Knapsack
static vector<u128> solve_A(int N) {
    vector<u128> res(N + 1, 0);
    res[0] = 1;
    if (N >= 1) res[1] = 1;
    for (int v = 2; v <= N; ++v)
        for (int n = v; n <= N; n += v)
            res[n] += 1;

    vector<bool> is_prime(N + 1, true);
    is_prime[0] = is_prime[1] = false;
    for (int p = 2; p * p <= N; ++p)
        if (is_prime[p])
            for (int k = p * p; k <= N; k += p) is_prime[k] = false;

    vector<int> comps;
    for (int x = 4; x <= N; ++x) if (!is_prime[x]) comps.push_back(x);

    vector<vector<uint8_t>> gmat(N + 1, vector<uint8_t>(N + 1, 0));
    for (int i : comps)
        for (int j : comps)
            gmat[i][j] = (std::gcd(i, j) > 1);

    vector<int> S;
    vector<u128> ways(N + 1, 0);
    int M = comps.size();

    auto dfs = [&](auto& self, int start_idx, int cur_sum) -> void {
        int k = S.size();
        if (k >= 2) {
            uint64_t vis = 1;
            int q[64], qh = 0, qt = 0;
            q[qt++] = 0;
            while (qh < qt) {
                int u = q[qh++];
                for (int w = 0; w < k; ++w) {
                    if (!(vis & (1ULL << w)) && gmat[S[u]][S[w]]) {
                        vis |= (1ULL << w);
                        q[qt++] = w;
                    }
                }
            }
            if (qt == k) {
                int rem = N - cur_sum;
                fill(ways.begin(), ways.begin() + rem + 1, 0);
                ways[0] = 1;
                for (int v : S) {
                    for (int s = v; s <= rem; ++s) ways[s] += ways[s - v];
                }
                for (int s = 0; s <= rem; ++s) res[cur_sum + s] += ways[s];
            }
        }
        int rem = N - cur_sum;
        for (int idx = start_idx; idx < M; ++idx) {
            int x = comps[idx];
            if (x > rem) break;
            if (k == 0 && 2 * x + 1 > N) break;
            bool div = false;
            for (int v : S) if (x % v == 0) { div = true; break; }
            if (div) continue;
            S.push_back(x);
            self(self, idx + 1, cur_sum + x);
            S.pop_back();
        }
    };
    dfs(dfs, 0, 0);
    return res;
}

// Solver B: Completely Independent Descending Composite Generation (no gcd-prime theorem assumed?
// Even stronger: includes ALL x in 2..N in descending order!) + Union-Find + Euler-style inclusion of multiplicities!
static vector<u128> solve_B(int N) {
    vector<u128> res(N + 1, 0);
    res[0] = 1;
    if (N >= 1) res[1] = 1;
    for (int v = 2; v <= N; ++v)
        for (int n = v; n <= N; n += v)
            res[n] += 1;

    vector<int> S;
    vector<u128> ways(N + 1, 0);

    auto uf_connected = [&](const vector<int>& A) -> bool {
        int k = A.size();
        int parent[64];
        for (int i = 0; i < k; ++i) parent[i] = i;
        auto find = [&](int a) {
            while (parent[a] != a) { parent[a] = parent[parent[a]]; a = parent[a]; }
            return a;
        };
        int comps = k;
        for (int i = 0; i < k; ++i) {
            for (int j = i + 1; j < k; ++j) {
                if (std::gcd(A[i], A[j]) > 1) {
                    int ra = find(i), rb = find(j);
                    if (ra != rb) { parent[ra] = rb; comps--; }
                }
            }
        }
        return comps == 1;
    };

    auto dfs = [&](auto& self, int max_x, int cur_sum) -> void {
        int k = S.size();
        if (k >= 2 && uf_connected(S)) {
            int rem = N - cur_sum;
            // Independent backward-iterated 1-part convolution per element `v`
            fill(ways.begin(), ways.begin() + rem + 1, 0);
            ways[0] = 1;
            for (int v : S) {
                for (int s = rem; s >= 0; --s) {
                    if (ways[s] == 0) continue;
                    u128 w = ways[s];
                    for (int t = s + v; t <= rem; t += v) ways[t] += w;
                }
            }
            for (int s = 0; s <= rem; ++s) res[cur_sum + s] += ways[s];
        }
        int rem = N - cur_sum;
        for (int x = min(max_x, rem); x >= 2; --x) {
            bool div = false;
            for (int v : S) if (v % x == 0) { div = true; break; }
            if (div) continue;
            S.push_back(x);
            self(self, x - 1, cur_sum + x);
            S.pop_back();
        }
    };
    dfs(dfs, N, 0);
    return res;
}

// Brute force partition enumeration checking definition literally on every partition of 0..42
static vector<u64> brute_partitions(int max_n) {
    vector<u64> cnt(max_n + 1, 0);
    cnt[0] = 1;
    vector<int> y;
    auto check_part = [&]() -> bool {
        int k = y.size();
        if (k == 1) return true;
        // Check distinct parts pairwise indivisible
        for (int i = 0; i < k; ++i) {
            for (int j = i + 1; j < k; ++j) {
                if (y[i] != y[j] && (y[i] % y[j] == 0 || y[j] % y[i] == 0)) return false;
            }
        }
        // Check connected GCD graph on vertices 0..k-1
        vector<uint8_t> vis(k, 0);
        vector<int> q = {0};
        vis[0] = 1;
        for (size_t qi = 0; qi < q.size(); ++qi) {
            int u = q[qi];
            for (int w = 0; w < k; ++w) {
                if (!vis[w] && std::gcd(y[u], y[w]) > 1) {
                    vis[w] = 1;
                    q.push_back(w);
                }
            }
        }
        return (int)q.size() == k;
    };
    for (int n = 1; n <= max_n; ++n) {
        u64 c = 0;
        auto gen = [&](auto& self, int rem, int max_p) -> void {
            if (rem == 0) { if (check_part()) c++; return; }
            for (int p = min(rem, max_p); p >= 1; --p) {
                y.push_back(p);
                self(self, rem - p, p);
                y.pop_back();
            }
        };
        gen(gen, n, n);
        cnt[n] = c;
    }
    return cnt;
}

int main() {
    auto t0 = chrono::high_resolution_clock::now();
    const int MAXN = 200;

    auto resA = solve_A(MAXN);
    auto t1 = chrono::high_resolution_clock::now();

    auto resB = solve_B(MAXN);
    auto t2 = chrono::high_resolution_clock::now();

    for (int i = 0; i < (int)OEIS_A329632.size(); ++i) {
        assert(resA[i] == OEIS_A329632[i]);
    }
    cout << "OEIS A329632 exact match: 41/41 OK\n";

    for (int n = 0; n <= MAXN; ++n) {
        assert(resA[n] == resB[n]);
    }
    cout << "Solver A vs Solver B (Descending Union-Find + Backward Multiplicity): 201/201 exact agreement!\n";
    cout << "  Solver A time (n=0..200): " << chrono::duration<double>(t1 - t0).count() << "s\n";
    cout << "  Solver B time (n=0..200): " << chrono::duration<double>(t2 - t1).count() << "s\n";

    auto bf = brute_partitions(42);
    for (int n = 0; n <= 42; ++n) {
        assert(resA[n] == bf[n]);
    }
    cout << "Direct Exhaustive Partition Brute Force (n=0..42): 43/43 OK\n";

    ofstream out("/home/antigravity/erdos_straus_lab/discoveries/a329632_results.txt");
    out << "# A329632 verified results (n=0.." << MAXN << ")\n";
    for (int n = 0; n <= MAXN; ++n) {
        out << n << " " << to_str128(resA[n]) << "\n";
    }
    out.close();
    cout << "a(40)=" << to_str128(resA[40]) << ", a(100)=" << to_str128(resA[100])
         << ", a(200)=" << to_str128(resA[200]) << "\n";
    return 0;
}
