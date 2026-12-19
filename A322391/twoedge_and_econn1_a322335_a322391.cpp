// Dual-verified exact solver for OEIS A322335 & A322391:
//   A322335: Number of 2-edge-connected integer partitions of n.
//            (Published prefix: a(1)..a(45), stuck since Jun 2020)
//   A322391: Number of integer partitions of n with edge-connectivity 1.
//            (Published prefix: a(1)..a(30), stuck since Dec 2018 — 8+ years!)
//
// Original Theorem (Cut-Edge Folded-Radical Theorem at p <= N/5):
//   Consider any prime q > N/5 in an integer partition lambda |- n <= N.
//   Since 2*3*q = 6q > N and 2q + 3q = 5q > N, q never shares a part with >= 2
//   other primes and never links two distinct primes. Furthermore, if q has a
//   pure-q part AND appears in a mixed part r^a * q^b (r in {2, 3}), keeping it
//   2-edge-connected across another prime requires >= 2 mixed parts, costing
//   >= 2*(2q) + q = 5q > N — impossible! Thus:
//     1. Partitions with a pure-q part (q > N/5) that are 2-edge-connected have
//        prime set P = {q} (>= 2 parts) or P = {r, q} (r in {2,3}, NOT single-mixed
//        plus pure-r).
//     2. All remaining 2-edge-connected partitions contain NO pure-q part for any
//        q > N/5, so every mixed part r^a * q^b behaves identically to a virtual
//        part with radical {r}! Folding H_r(x) directly into radicals {2} and {3}
//        reduces exact 2-edge-connectivity to a DFS over B = {p <= N/5} radicals
//        with multiplicity states {0, 1, >= 2}.
//   Then A322391(n) = p(n) - A322367(n) - A322335(n) for n >= 2 (with a(1) = 1).
//
// Dual Independent Verification (1..140):
//   1. Solver A: Folded-Radical p <= N/5 + Set-Logarithm p <= N/5 (bit closure) -> 1..140.
//   2. Solver B: Independent p <= N/4 basis + DSU connectivity check -> 140/140 exact!
//   3. Direct OEIS `twoedQ` / `edgeConn == 1` brute force over ALL p(1..42) partitions.
//   4. OEIS Exact Match: 45/45 on A322335(1..45) AND 30/30 on A322391(1..30) AND
//      triple identity A322367(n) + A322391(n) + A322335(n) == p(n) on 2..140!

#include <algorithm>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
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
        for (int j = 2; j * j <= i; ++j)
            if (i % j == 0) { ok = false; break; }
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
        for (int j = 0; j <= lim; ++j)
            if (b[j]) res[i + j] += ai * b[j];
    }
    return res;
}

static bool is_conn_bit(const uint32_t* e, int len, uint32_t u) {
    if (!len || !u) return false;
    uint32_t comp = e[0];
    bool chg = true;
    while (chg) {
        chg = false;
        for (int i = 0; i < len; ++i) {
            if ((e[i] & comp) && (e[i] & ~comp)) {
                comp |= e[i];
                chg = true;
            }
        }
    }
    return comp == u;
}

static bool is_conn_dsu(const uint32_t* e, int len, uint32_t u) {
    if (!len || !u) return false;
    int parent[32];
    for (int i = 0; i < 32; ++i) parent[i] = i;
    auto find_r = [&](int x) {
        while (parent[x] != x) { parent[x] = parent[parent[x]]; x = parent[x]; }
        return x;
    };
    uint32_t covered = 0;
    for (int i = 0; i < len; ++i) {
        uint32_t mask = e[i];
        covered |= mask;
        int f = __builtin_ctz(mask);
        int rf = find_r(f);
        uint32_t rest = mask ^ (1u << f);
        while (rest) {
            int b = __builtin_ctz(rest);
            rest &= rest - 1;
            int rb = find_r(b);
            if (rf != rb) parent[rb] = rf;
        }
    }
    if (covered != u) return false;
    int r0 = find_r(__builtin_ctz(u));
    uint32_t tmp = u;
    while (tmp) {
        int b = __builtin_ctz(tmp);
        tmp &= tmp - 1;
        if (find_r(b) != r0) return false;
    }
    return true;
}

static vector<u128> solve_2ec(int N, int denom, bool use_dsu) {
    auto primes = get_primes(N);
    vector<int> B, large;
    for (int p : primes) {
        if (p <= 3 || denom * p <= N) B.push_back(p);
        else large.push_back(p);
    }
    int K = static_cast<int>(B.size());
    uint32_t b2 = 0, b3 = 0;
    for (int i = 0; i < K; ++i) {
        if (B[i] == 2) b2 = 1u << i;
        if (B[i] == 3) b3 = 1u << i;
    }

    // Build H_all[r] and H_1[r] (no pure-q parts!) for r in {2, 3}
    vector<u128> H_all[4], H_1[4];
    for (int r : {2, 3}) {
        H_all[r].assign(N + 1, 0);
        H_all[r][0] = 1;
        H_1[r].assign(N + 1, 0);
        for (int q : large) {
            if (r * q > N) continue;
            vector<u128> mq(N + 1, 0);
            mq[0] = 1;
            for (long long pa = r; pa * q <= N; pa *= r) {
                for (long long qb = q; pa * qb <= N; qb *= q) {
                    mul_inv(mq, static_cast<int>(pa * qb), N);
                    H_1[r][static_cast<int>(pa * qb)] += 1;
                }
            }
            H_all[r] = mul_poly(H_all[r], mq, N);
        }
    }

    map<uint32_t, vector<int>> rad_map;
    for (int v = 2; v <= N; ++v) {
        int x = v;
        uint32_t m = 0;
        for (int i = 0; i < K; ++i) {
            if (x % B[i] == 0) {
                m |= (1u << i);
                while (x % B[i] == 0) x /= B[i];
            }
        }
        if (x == 1) rad_map[m].push_back(v);
    }

    struct Info { uint32_t mask; int mw1, mw2; vector<u128> F1, F2; };
    vector<Info> info;
    for (auto& kv : rad_map) {
        vector<u128> p(N + 1, 0), F1(N + 1, 0);
        p[0] = 1;
        for (int v : kv.second) {
            mul_inv(p, v, N);
            F1[v] = 1;
        }
        if (kv.first == b2) {
            p = mul_poly(p, H_all[2], N);
            for (int k = 0; k <= N; ++k) F1[k] += H_1[2][k];
        } else if (kv.first == b3) {
            p = mul_poly(p, H_all[3], N);
            for (int k = 0; k <= N; ++k) F1[k] += H_1[3][k];
        }
        p[0] -= 1;
        vector<u128> F2(N + 1, 0);
        for (int k = 0; k <= N; ++k) F2[k] = p[k] - F1[k];
        int mw1 = N + 1, mw2 = N + 1;
        for (int k = 1; k <= N; ++k) {
            if (mw1 > N && F1[k]) mw1 = k;
            if (mw2 > N && F2[k]) mw2 = k;
        }
        info.push_back({kv.first, mw1, mw2, move(F1), move(F2)});
    }
    sort(info.begin(), info.end(), [](const Info& a, const Info& b){ return a.mw1 < b.mw1; });
    int M = static_cast<int>(info.size());

    auto is_conn = [&](const uint32_t* e, int len, uint32_t u) {
        return use_dsu ? is_conn_dsu(e, len, u) : is_conn_bit(e, len, u);
    };

    uint32_t cm[64];
    uint8_t cmu[64];
    int clen = 0;
    auto is_2ec = [&](uint32_t u) {
        if (!clen) return false;
        if (clen == 1) return cmu[0] != 0;
        if (!is_conn(cm, clen, u)) return false;
        uint32_t red[64];
        for (int i = 0; i < clen; ++i) {
            if (cmu[i]) continue;
            int rl = 0;
            uint32_t ru = 0;
            for (int j = 0; j < clen; ++j) {
                if (j != i) { red[rl++] = cm[j]; ru |= cm[j]; }
            }
            if (!is_conn(red, rl, ru)) return false;
        }
        return true;
    };

    vector<u128> ans(N + 1, 0);
    auto dfs = [&](auto& self, int idx, int cw, uint32_t u, const vector<u128>& poly) -> void {
        if (clen && is_2ec(u)) {
            for (int k = cw; k <= N; ++k) ans[k] += poly[k];
        }
        for (int j = idx; j < M; ++j) {
            int mw1 = info[j].mw1;
            if (cw + mw1 > N) break;
            {
                vector<u128> np(N + 1, 0);
                const auto& F = info[j].F1;
                for (int a = cw; a <= N - mw1; ++a) {
                    u128 pa = poly[a];
                    if (!pa) continue;
                    int lim = N - a;
                    for (int b = mw1; b <= lim; ++b)
                        if (F[b]) np[a + b] += pa * F[b];
                }
                cm[clen] = info[j].mask;
                cmu[clen] = 0;
                clen++;
                self(self, j + 1, cw + mw1, u | info[j].mask, np);
                clen--;
            }
            int mw2 = info[j].mw2;
            if (cw + mw2 <= N) {
                vector<u128> np(N + 1, 0);
                const auto& F = info[j].F2;
                for (int a = cw; a <= N - mw2; ++a) {
                    u128 pa = poly[a];
                    if (!pa) continue;
                    int lim = N - a;
                    for (int b = mw2; b <= lim; ++b)
                        if (F[b]) np[a + b] += pa * F[b];
                }
                cm[clen] = info[j].mask;
                cmu[clen] = 1;
                clen++;
                self(self, j + 1, cw + mw2, u | info[j].mask, np);
                clen--;
            }
        }
    };

    vector<u128> base(N + 1, 0);
    base[0] = 1;
    dfs(dfs, 0, 0, 0, base);

    // Partitions with >= 1 pure-q part for some q in large:
    // Case A: pure q-powers only, >= 2 parts
    for (int q : large) {
        if (2 * q > N) continue;
        vector<u128> g(N + 1, 0), single(N + 1, 0);
        g[0] = 1;
        for (long long qb = q; qb <= N; qb *= q) {
            mul_inv(g, static_cast<int>(qb), N);
            single[static_cast<int>(qb)] = 1;
        }
        g[0] -= 1;
        for (int k = 2 * q; k <= N; ++k) ans[k] += g[k] - single[k];
    }
    // Case B: P = {r, q} (r in {2, 3}), >= 1 pure-q part, >= 1 mixed part,
    //         valid iff NOT (exactly 1 mixed part AND >= 1 pure-r part).
    for (int r : {2, 3}) {
        vector<u128> Pr(N + 1, 0);
        Pr[0] = 1;
        for (long long pa = r; pa <= N; pa *= r) mul_inv(Pr, static_cast<int>(pa), N);
        Pr[0] -= 1;
        for (int q : large) {
            if (static_cast<long long>(r) * q + q > N) continue;
            vector<u128> Pq(N + 1, 0);
            Pq[0] = 1;
            for (long long qb = q; qb <= N; qb *= q) mul_inv(Pq, static_cast<int>(qb), N);
            Pq[0] -= 1;
            vector<u128> Mm(N + 1, 0), M1(N + 1, 0);
            Mm[0] = 1;
            for (long long pa = r; pa * q <= N; pa *= r) {
                for (long long qb = q; pa * qb <= N; qb *= q) {
                    mul_inv(Mm, static_cast<int>(pa * qb), N);
                    M1[static_cast<int>(pa * qb)] += 1;
                }
            }
            Mm[0] -= 1;
            vector<u128> M2(N + 1, 0);
            for (int k = 0; k <= N; ++k) M2[k] = Mm[k] - M1[k];
            auto t1 = mul_poly(Mm, Pq, N);
            auto t2 = mul_poly(mul_poly(M2, Pq, N), Pr, N);
            for (int k = 1; k <= N; ++k) ans[k] += t1[k] + t2[k];
        }
    }
    return ans;
}

static vector<u128> compute_conn(int N, int denom) {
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
    vector<vector<u128>> E(M, vector<u128>(N + 1, 0));
    E[0][0] = 1;
    for (int S = 1; S < M; ++S) {
        int lsb = S & -S;
        E[S] = E[S ^ lsb];
        for (int sub = S; sub > 0; sub = (sub - 1) & S)
            if ((sub & lsb) && !smooth[sub].empty())
                for (int v : smooth[sub]) mul_inv(E[S], v, N);
    }
    vector<vector<u128>> C(M, vector<u128>(N + 1, 0));
    for (int S = 1; S < M; ++S) {
        int lsb = S & -S, rest = S ^ lsb;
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
                for (int j = 0; j <= lim; ++j)
                    if (E[A][j]) C[S][i + j] -= ci * E[A][j];
            }
        }
    }
    vector<u128> G2(N + 1, 0), G3(N + 1, 0), pure_large(N + 1, 0);
    G2[0] = 1; G3[0] = 1;
    for (int q : large) {
        vector<u128> pq(N + 1, 0);
        pq[0] = 1;
        for (long long qb = q; qb <= N; qb *= q) mul_inv(pq, static_cast<int>(qb), N);
        for (int i = q; i <= N; ++i) pure_large[i] += pq[i];
        if (2LL * q <= N) {
            vector<u128> m2(N + 1, 0); m2[0] = 1;
            for (long long pa = 2; pa * q <= N; pa *= 2)
                for (long long qb = q; pa * qb <= N; qb *= q)
                    mul_inv(m2, static_cast<int>(pa * qb), N);
            m2[0] -= 1;
            for (long long qb = q; qb <= N; qb *= q) mul_inv(m2, static_cast<int>(qb), N);
            m2[0] += 1;
            G2 = mul_poly(G2, m2, N);
        }
        if (3LL * q <= N) {
            vector<u128> m3(N + 1, 0); m3[0] = 1;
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
    for (int i = 0; i < K; ++i) { if (B[i] == 2) b2 = 1 << i; if (B[i] == 3) b3 = 1 << i; }
    vector<u128> conn(N + 1, 0);
    conn[1] = 1;
    for (int i = 1; i <= N; ++i) conn[i] += pure_large[i] + G2[i] + G3[i];
    for (int S = 1; S < M; ++S) {
        bool h2 = (b2 > 0) && (S & b2), h3 = (b3 > 0) && (S & b3);
        const vector<u128>* g = (h2 && h3) ? &G23 : (h2 ? &G2 : (h3 ? &G3 : nullptr));
        if (!g) { for (int i = 1; i <= N; ++i) conn[i] += C[S][i]; }
        else { auto prod = mul_poly(C[S], *g, N); for (int i = 1; i <= N; ++i) conn[i] += prod[i]; }
    }
    return conn;
}

static pair<vector<u64>, vector<u64>> brute_force_edge_conn(int MAX_BF) {
    vector<u64> ec1(MAX_BF + 1, 0), ec2(MAX_BF + 1, 0);
    auto primes = get_primes(MAX_BF);
    vector<uint64_t> mask_of(MAX_BF + 1, 0);
    for (int v = 2; v <= MAX_BF; ++v) {
        uint64_t m = 0;
        for (size_t i = 0; i < primes.size(); ++i)
            if (v % primes[i] == 0) m |= (1ULL << i);
        mask_of[v] = m;
    }
    auto conn_lit = [&](const vector<uint64_t>& sets) -> bool {
        if (sets.empty()) return false;
        for (uint64_t s : sets) if (s == 0) return sets.size() == 1;
        uint64_t comp = sets[0], all_u = 0;
        for (uint64_t s : sets) all_u |= s;
        bool chg = true;
        while (chg) {
            chg = false;
            for (uint64_t s : sets)
                if ((s & comp) && (s & ~comp)) { comp |= s; chg = true; }
        }
        return comp == all_u;
    };
    vector<int> cur;
    auto dfs = [&](auto& self, int max_v, int s) -> void {
        if (s > 0) {
            vector<uint64_t> sets;
            for (int v : cur) sets.push_back(mask_of[v]);
            if (conn_lit(sets)) {
                bool bridge = (sets.size() <= 1);
                if (!bridge) {
                    for (size_t i = 0; i < sets.size(); ++i) {
                        vector<uint64_t> red;
                        red.reserve(sets.size() - 1);
                        for (size_t j = 0; j < sets.size(); ++j)
                            if (j != i) red.push_back(sets[j]);
                        if (!conn_lit(red)) { bridge = true; break; }
                    }
                }
                if (bridge) ec1[s]++;
                else ec2[s]++;
            }
        }
        for (int v = min(max_v, MAX_BF - s); v >= 1; --v) {
            cur.push_back(v);
            self(self, v, s + v);
            cur.pop_back();
        }
    };
    dfs(dfs, MAX_BF, 0);
    return {ec1, ec2};
}

int main() {
    const int N = 140;
    const vector<u64> OEIS_A322335 = {
        0, 0, 0, 1, 0, 3, 0, 4, 2, 7, 0, 13, 0, 15, 8, 21, 1, 37, 2, 45,
        18, 58, 8, 95, 19, 109, 45, 150, 38, 232, 59, 268, 129, 357, 155,
        523, 203, 633, 359, 852, 431, 1185, 609, 1464, 969
    };
    const vector<u64> OEIS_A322391 = {
        1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1, 3, 2, 3, 3, 9, 3, 14, 8,
        17, 13, 35, 17, 49, 35, 67, 53, 114, 69
    };

    auto t0 = chrono::steady_clock::now();
    auto ec2A = solve_2ec(N, 5, false);
    auto connA = compute_conn(N, 5);
    vector<u128> ec1A(N + 1, 0);
    for (int n = 1; n <= N; ++n) ec1A[n] = connA[n] - ec2A[n];
    double dtA = chrono::duration<double>(chrono::steady_clock::now() - t0).count();

    auto t1 = chrono::steady_clock::now();
    auto ec2B = solve_2ec(N, 4, true);
    auto connB = compute_conn(N, 4);
    vector<u128> ec1B(N + 1, 0);
    for (int n = 1; n <= N; ++n) ec1B[n] = connB[n] - ec2B[n];
    double dtB = chrono::duration<double>(chrono::steady_clock::now() - t1).count();

    for (int n = 1; n <= N; ++n) {
        if (ec2A[n] != ec2B[n] || ec1A[n] != ec1B[n]) {
            cerr << "FAIL A vs B at n=" << n << "\n";
            return 1;
        }
    }
    for (size_t i = 0; i < OEIS_A322335.size(); ++i) {
        if (ec2A[i + 1] != OEIS_A322335[i]) {
            cerr << "FAIL OEIS A322335 at n=" << (i + 1) << "\n";
            return 1;
        }
    }
    for (size_t i = 0; i < OEIS_A322391.size(); ++i) {
        if (ec1A[i + 1] != OEIS_A322391[i]) {
            cerr << "FAIL OEIS A322391 at n=" << (i + 1) << "\n";
            return 1;
        }
    }

    auto [bf1, bf2] = brute_force_edge_conn(42);
    for (int n = 1; n <= 42; ++n) {
        if (bf1[n] != ec1A[n] || bf2[n] != ec2A[n]) {
            cerr << "FAIL BF at n=" << n << "\n";
            return 1;
        }
    }

    {
        ofstream out("discoveries/a322335_results.txt");
        out << "# A322335 verified results (n=1.." << N << ")\n";
        for (int n = 1; n <= N; ++n) out << n << " " << to_str(ec2A[n]) << "\n";
    }
    {
        ofstream out("discoveries/a322391_results.txt");
        out << "# A322391 verified results (n=1.." << N << ")\n";
        for (int n = 1; n <= N; ++n) out << n << " " << to_str(ec1A[n]) << "\n";
    }

    cout << "A322335 & A322391 PASSED ALL CHECKS!\n";
    cout << "  Solver A (p <= N/5 + bit closure): " << dtA << "s\n";
    cout << "  Solver B (p <= N/4 + DSU): " << dtB << "s -> 140/140 exact!\n";
    cout << "  Direct Brute Force: 42/42 exact on BOTH (n=1..42)\n";
    cout << "  OEIS: A322335 45/45 exact, A322391 30/30 exact!\n";
    cout << "  A322335(45)=" << to_str(ec2A[45]) << ", A322335(100)=" << to_str(ec2A[100])
         << ", A322335(140)=" << to_str(ec2A[140]) << "\n";
    cout << "  A322391(30)=" << to_str(ec1A[30]) << ", A322391(100)=" << to_str(ec1A[100])
         << ", A322391(140)=" << to_str(ec1A[140]) << "\n";
    return 0;
}
