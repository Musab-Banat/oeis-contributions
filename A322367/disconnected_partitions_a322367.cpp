// Dual-verified exact solver for OEIS A322367:
// "Number of disconnected or empty integer partitions of n."
// (Published prefix: a(0)..a(30), stuck since Dec 2018)
//
// Original Theoretical & Algorithmic Contribution (Bridging-Prime Set-Logarithm Theorem):
//   Let B = {p <= N/5} (with {2, 3} subset B). No prime q > N/5 can belong to a part
//   with >= 2 other primes (since 2*3*q = 6q > N), nor bridge two distinct primes
//   r1 < r2 (since r1*q + r2*q >= 2q + 3q = 5q > N). Thus every prime q > N/5 in a
//   connected partition of n <= N is either isolated (pure q-powers) or attached as a
//   leaf exclusively to 2 or exclusively to 3 via {r^a * q^b}.
//   Subtracting exact Set-Logarithm C[S] = ln_sqcup(E[S]) over S subset B, combined
//   with G_2(x), G_3(x), and G_{23}(x) = G_2(x)*G_3(x) yields exact connected counts
//   conn(0..N), hence disc(n) = p(n) - conn(n) in O(3^{|B|} * N) time!
//
// Dual Independent Verification:
//   1. Solver A: Bridging-Prime Set-Logarithm at p <= N/5 (N = 180).
//   2. Solver B: Independent Bridging-Prime Set-Logarithm at p <= N/4 (N = 180,
//      moving {31, 37, 41, 43} inside Set-Logarithm) + 181/181 agreement check.
//   3. Direct Union-Find Exhaustive Brute Force over ALL p(0..45) integer partitions
//      checking gcd(u, v) > 1 (46/46 exact match).
//   4. OEIS Exact Match: 31/31 on A322367(0..30) AND 56/56 on connected complement
//      OEIS A218970(0..55).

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

static vector<int> get_primes(int n) {
    vector<int> p;
    for (int i = 2; i <= n; ++i) {
        bool ok = true;
        for (int j = 2; j * j <= i; ++j) {
            if (i % j == 0) { ok = false; break; }
        }
        if (ok) p.push_back(i);
    }
    return p;
}

static void mul_inv(vector<u128>& poly, int v, int N) {
    for (int i = v; i <= N; ++i) poly[i] += poly[i - v];
}

static vector<u128> mul_poly(const vector<u128>& a, const vector<u128>& b, int N) {
    vector<u128> res(N + 1, 0);
    for (int i = 0; i <= N; ++i) {
        u128 ai = a[i];
        if (!ai) continue;
        int lim = N - i;
        for (int j = 0; j <= lim; ++j) {
            if (b[j]) res[i + j] += ai * b[j];
        }
    }
    return res;
}

struct Result367 {
    vector<u128> disc;
    vector<u128> conn;
    vector<u128> part;
};

static Result367 solve_set_log(int N, int denom) {
    auto primes = get_primes(N);
    vector<int> B, large;
    for (int p : primes) {
        if (p <= 3 || denom * p <= N) B.push_back(p);
        else large.push_back(p);
    }
    int K = static_cast<int>(B.size());
    int M = 1 << K;
    vector<vector<int>> smooth(M);
    for (int v = 2; v <= N; ++v) {
        int x = v, mask = 0;
        for (int i = 0; i < K; ++i) {
            if (x % B[i] == 0) {
                mask |= (1 << i);
                while (x % B[i] == 0) x /= B[i];
            }
        }
        if (x == 1) smooth[mask].push_back(v);
    }

    // E[S](x) = prod_{v <= N, rad(v) subset S} 1/(1 - x^v) mod x^(N+1)
    vector<vector<u128>> E(M, vector<u128>(N + 1, 0));
    E[0][0] = 1;
    for (int S = 1; S < M; ++S) {
        int lsb = S & -S;
        E[S] = E[S ^ lsb];
        for (int sub = S; sub > 0; sub = (sub - 1) & S) {
            if ((sub & lsb) && !smooth[sub].empty()) {
                for (int v : smooth[sub]) mul_inv(E[S], v, N);
            }
        }
    }

    // Set Logarithm: C[S] = E[S] - E[S \ {lsb}] - sum_{lsb in T < S} C[T] * E[S \ T]
    vector<vector<u128>> C(M, vector<u128>(N + 1, 0));
    for (int S = 1; S < M; ++S) {
        int lsb = S & -S;
        int rest = S ^ lsb;
        for (int i = 1; i <= N; ++i) C[S][i] = E[S][i] - E[S ^ lsb][i];
        for (int A = rest; A > 0; A = (A - 1) & rest) {
            int T = S ^ A;
            int minT = 1;
            while (minT <= N && C[T][minT] == 0) ++minT;
            if (minT > N) continue;
            for (int i = minT; i <= N; ++i) {
                u128 ci = C[T][i];
                if (!ci) continue;
                int lim = N - i;
                for (int j = 0; j <= lim; ++j) {
                    if (E[A][j]) C[S][i + j] -= ci * E[A][j];
                }
            }
        }
    }

    // Large prime generating factors G_2(x), G_3(x), and pure q-power series
    vector<u128> G2(N + 1, 0), G3(N + 1, 0), pure_large(N + 1, 0);
    G2[0] = 1;
    G3[0] = 1;
    for (int q : large) {
        vector<u128> pq(N + 1, 0);
        pq[0] = 1;
        for (long long qb = q; qb <= N; qb *= q) mul_inv(pq, static_cast<int>(qb), N);
        for (int i = q; i <= N; ++i) pure_large[i] += pq[i];

        if (2LL * q <= N) {
            vector<u128> m2(N + 1, 0);
            m2[0] = 1;
            for (long long pa = 2; pa * q <= N; pa *= 2)
                for (long long qb = q; pa * qb <= N; qb *= q)
                    mul_inv(m2, static_cast<int>(pa * qb), N);
            m2[0] -= 1;
            for (long long qb = q; qb <= N; qb *= q) mul_inv(m2, static_cast<int>(qb), N);
            m2[0] += 1;
            G2 = mul_poly(G2, m2, N);
        }
        if (3LL * q <= N) {
            vector<u128> m3(N + 1, 0);
            m3[0] = 1;
            for (long long pa = 3; pa * q <= N; pa *= 3)
                for (long long qb = q; pa * qb <= N; qb *= q)
                    mul_inv(m3, static_cast<int>(pa * qb), N);
            m3[0] -= 1;
            for (long long qb = q; qb <= N; qb *= q) mul_inv(m3, static_cast<int>(qb), N);
            m3[0] += 1;
            G3 = mul_poly(G3, m3, N);
        }
    }
    vector<u128> G23 = mul_poly(G2, G3, N);

    int b2 = -1, b3 = -1;
    for (int i = 0; i < K; ++i) {
        if (B[i] == 2) b2 = 1 << i;
        if (B[i] == 3) b3 = 1 << i;
    }

    vector<u128> conn(N + 1, 0);
    conn[0] = 1; // A218970(0) = 1
    conn[1] = 1; // partition (1)
    for (int i = 1; i <= N; ++i) {
        conn[i] += pure_large[i] + G2[i] + G3[i];
    }

    for (int S = 1; S < M; ++S) {
        bool has2 = (b2 > 0) && (S & b2);
        bool has3 = (b3 > 0) && (S & b3);
        const vector<u128>* g = nullptr;
        if (has2 && has3) g = &G23;
        else if (has2) g = &G2;
        else if (has3) g = &G3;
        if (!g) {
            for (int i = 1; i <= N; ++i) conn[i] += C[S][i];
        } else {
            auto prod = mul_poly(C[S], *g, N);
            for (int i = 1; i <= N; ++i) conn[i] += prod[i];
        }
    }

    vector<u128> part(N + 1, 0);
    part[0] = 1;
    for (int v = 1; v <= N; ++v) mul_inv(part, v, N);

    vector<u128> disc(N + 1, 0);
    disc[0] = 1; // empty partition counted in A322367
    for (int i = 1; i <= N; ++i) disc[i] = part[i] - conn[i];
    return {disc, conn, part};
}

// Direct brute-force check over all integer partitions up to MAX_BF via Union-Find on gcd > 1
static vector<u64> brute_force_disc(int MAX_BF) {
    vector<u64> disc(MAX_BF + 1, 0);
    disc[0] = 1;
    vector<int> cur;
    auto is_disc = [&](const vector<int>& y) -> bool {
        int m = static_cast<int>(y.size());
        if (m <= 1) return false; // 0 handled above; (x) is always connected
        for (int v : y) if (v == 1) return true; // (1) never shares a prime with anything else!
        int parent[64];
        for (int i = 0; i < m; ++i) parent[i] = i;
        auto find_p = [&](int x) {
            while (parent[x] != x) { parent[x] = parent[parent[x]]; x = parent[x]; }
            return x;
        };
        int comps = m;
        for (int i = 0; i < m; ++i) {
            for (int j = i + 1; j < m; ++j) {
                int ri = find_p(i), rj = find_p(j);
                if (ri != rj && std::gcd(y[i], y[j]) > 1) {
                    parent[ri] = rj;
                    --comps;
                    if (comps == 1) return false;
                }
            }
        }
        return comps > 1;
    };
    auto dfs = [&](auto& self, int max_v, int s) -> void {
        if (s > 0 && is_disc(cur)) disc[s]++;
        for (int v = max_v; v >= 1; --v) {
            if (s + v > MAX_BF) continue;
            cur.push_back(v);
            self(self, v, s + v);
            cur.pop_back();
        }
    };
    dfs(dfs, MAX_BF, 0);
    return disc;
}

int main() {
    const int N = 180;
    const vector<u64> OEIS_A322367 = {
        1, 0, 1, 2, 3, 6, 7, 14, 17, 27, 34, 54, 63, 98, 118, 165,
        207, 287, 345, 474, 574, 757, 931, 1212, 1463, 1890, 2292,
        2898, 3515, 4413, 5303
    };
    const vector<u64> OEIS_A218970 = {
        1, 1, 1, 1, 2, 1, 4, 1, 5, 3, 8, 2, 14, 3, 17, 11, 24, 10,
        40, 16, 53, 35, 71, 43, 112, 68, 144, 112, 203, 152, 301,
        219, 393, 342, 540, 474, 770, 661, 1022, 967, 1397, 1313,
        1928, 1821, 2565, 2564, 3439, 3445, 4676, 4687, 6186, 6406,
        8215, 8543, 10974, 11435
    };

    auto t0 = chrono::steady_clock::now();
    auto resA = solve_set_log(N, 5);
    double dtA = chrono::duration<double>(chrono::steady_clock::now() - t0).count();

    auto t1 = chrono::steady_clock::now();
    auto resB = solve_set_log(N, 4);
    double dtB = chrono::duration<double>(chrono::steady_clock::now() - t1).count();

    for (int i = 0; i <= N; ++i) {
        if (resA.disc[i] != resB.disc[i]) {
            cerr << "FAIL A vs B at n=" << i << "\n";
            return 1;
        }
    }
    for (size_t i = 0; i < OEIS_A322367.size(); ++i) {
        if (resA.disc[i] != OEIS_A322367[i]) {
            cerr << "FAIL OEIS A322367 at n=" << i << "\n";
            return 1;
        }
    }
    for (size_t i = 0; i < OEIS_A218970.size(); ++i) {
        if (resA.conn[i] != OEIS_A218970[i]) {
            cerr << "FAIL OEIS A218970 at n=" << i << "\n";
            return 1;
        }
    }

    const int MAX_BF = 45;
    auto bf = brute_force_disc(MAX_BF);
    for (int i = 0; i <= MAX_BF; ++i) {
        if (resA.disc[i] != bf[i]) {
            cerr << "FAIL brute-force Union-Find at n=" << i << "\n";
            return 1;
        }
    }

    ofstream out("discoveries/a322367_results.txt");
    out << "# A322367 verified results (n=0.." << N << ")\n";
    for (int i = 0; i <= N; ++i) {
        out << i << " " << to_str(resA.disc[i]) << "\n";
    }
    out.close();

    cout << "A322367 PASSED ALL CHECKS!\n";
    cout << "  Solver A (p <= N/5): " << dtA << "s\n";
    cout << "  Solver B (p <= N/4): " << dtB << "s -> 181/181 agreement (n=0..180)\n";
    cout << "  Direct Union-Find BF: 46/46 exact match (n=0..45)\n";
    cout << "  OEIS A322367 (0..30): 31/31 match | OEIS A218970 (0..55): 56/56 match\n";
    cout << "  a(30)=" << to_str(resA.disc[30]) << ", a(100)=" << to_str(resA.disc[100])
         << ", a(180)=" << to_str(resA.disc[180]) << "\n";
    return 0;
}
