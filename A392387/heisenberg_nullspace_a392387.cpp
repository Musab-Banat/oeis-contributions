#include <algorithm>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <queue>
#include <tuple>
#include <vector>

using namespace std;
using u64 = uint64_t;
using u128 = __uint128_t;
using i128 = __int128_t;

// OEIS A392387 published terms for n = 2..34 (Thore Posske / Sean A. Irvine, Jan 2026)
static const vector<u64> OEIS_A392387 = {
    2ULL, 2ULL, 10ULL, 2ULL, 14ULL, 2ULL, 60ULL, 20ULL, 74ULL, 2ULL, 386ULL, 2ULL,
    434ULL, 346ULL, 2160ULL, 2ULL, 6124ULL, 2ULL, 13106ULL, 2866ULL, 15554ULL, 2ULL,
    122036ULL, 2312ULL, 93314ULL, 20000ULL, 467426ULL, 2ULL, 3475258ULL, 2ULL,
    2799360ULL, 231106ULL, 3359234ULL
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

static i128 gcd128(i128 a, i128 b) {
    if (a < 0) a = -a;
    if (b < 0) b = -b;
    while (b) {
        i128 t = a % b;
        a = b;
        b = t;
    }
    return a;
}

struct Frac {
    i128 n, d;
    Frac(i128 num = 0, i128 den = 1) : n(num), d(den) { norm(); }
    void norm() {
        if (d < 0) { n = -n; d = -d; }
        if (n == 0) { d = 1; return; }
        i128 g = gcd128(n < 0 ? -n : n, d);
        n /= g;
        d /= g;
    }
    bool is_zero() const { return n == 0; }
    Frac operator+(const Frac& o) const {
        i128 g = gcd128(d, o.d);
        return Frac(n * (o.d / g) + o.n * (d / g), (d / g) * o.d);
    }
    Frac operator-(const Frac& o) const {
        i128 g = gcd128(d, o.d);
        return Frac(n * (o.d / g) - o.n * (d / g), (d / g) * o.d);
    }
    Frac operator*(const Frac& o) const {
        i128 g1 = gcd128(n < 0 ? -n : n, o.d);
        i128 g2 = gcd128(o.n < 0 ? -o.n : o.n, d);
        return Frac((n / g1) * (o.n / g2), (d / g2) * (o.d / g1));
    }
    Frac operator/(const Frac& o) const {
        return (*this) * Frac(o.d, o.n);
    }
};

// =========================================================================
// Arbitrary-precision signed integer solely for constructing exact minimal
// Chebyshev polynomials Psi_{2n}(t) of 2*cos(pi/n) in Solver B without
// overflowing intermediate C_m(t) binomial coefficients.
// =========================================================================
struct BigInt {
    static const uint32_t BASE = 1000000000U;
    int sign = 0; // 0 if zero, +1 or -1
    vector<uint32_t> d;
    BigInt(i128 v = 0) { *this = v; }
    BigInt& operator=(i128 v) {
        d.clear();
        if (v == 0) { sign = 0; return *this; }
        sign = (v < 0) ? -1 : 1;
        u128 uv = (v < 0) ? -(u128)v : (u128)v;
        while (uv) { d.push_back((uint32_t)(uv % BASE)); uv /= BASE; }
        return *this;
    }
    bool is_zero() const { return sign == 0; }
    void trim() {
        while (!d.empty() && d.back() == 0) d.pop_back();
        if (d.empty()) sign = 0;
    }
    static int cmp_abs(const BigInt& a, const BigInt& b) {
        if (a.d.size() != b.d.size()) return a.d.size() < b.d.size() ? -1 : 1;
        for (int i = (int)a.d.size() - 1; i >= 0; --i)
            if (a.d[i] != b.d[i]) return a.d[i] < b.d[i] ? -1 : 1;
        return 0;
    }
    static BigInt add_abs(const BigInt& a, const BigInt& b, int sgn) {
        BigInt r;
        r.sign = sgn;
        size_t n = max(a.d.size(), b.d.size());
        r.d.assign(n + 1, 0);
        uint64_t carry = 0;
        for (size_t i = 0; i < n; ++i) {
            uint64_t cur = carry + (i < a.d.size() ? a.d[i] : 0) + (i < b.d.size() ? b.d[i] : 0);
            r.d[i] = (uint32_t)(cur % BASE);
            carry = cur / BASE;
        }
        r.d[n] = (uint32_t)carry;
        r.trim();
        return r;
    }
    static BigInt sub_abs(const BigInt& a, const BigInt& b, int sgn) {
        BigInt r;
        r.sign = sgn;
        r.d.assign(a.d.size(), 0);
        int64_t borrow = 0;
        for (size_t i = 0; i < a.d.size(); ++i) {
            int64_t cur = (int64_t)a.d[i] - borrow - (i < b.d.size() ? (int64_t)b.d[i] : 0);
            if (cur < 0) { cur += BASE; borrow = 1; } else borrow = 0;
            r.d[i] = (uint32_t)cur;
        }
        r.trim();
        return r;
    }
    BigInt operator-() const { BigInt r = *this; r.sign = -r.sign; return r; }
    BigInt operator+(const BigInt& o) const {
        if (sign == 0) return o;
        if (o.sign == 0) return *this;
        if (sign == o.sign) return add_abs(*this, o, sign);
        int c = cmp_abs(*this, o);
        if (c == 0) return BigInt(0);
        return (c > 0) ? sub_abs(*this, o, sign) : sub_abs(o, *this, o.sign);
    }
    BigInt operator-(const BigInt& o) const { return *this + (-o); }
    BigInt operator*(const BigInt& o) const {
        if (sign == 0 || o.sign == 0) return BigInt(0);
        BigInt r;
        r.sign = sign * o.sign;
        r.d.assign(d.size() + o.d.size(), 0);
        for (size_t i = 0; i < d.size(); ++i) {
            uint64_t carry = 0;
            for (size_t j = 0; j < o.d.size(); ++j) {
                uint64_t cur = (uint64_t)d[i] * o.d[j] + r.d[i + j] + carry;
                r.d[i + j] = (uint32_t)(cur % BASE);
                carry = cur / BASE;
            }
            if (carry) r.d[i + o.d.size()] += (uint32_t)carry;
        }
        r.trim();
        return r;
    }
    i128 to_i128() const {
        i128 v = 0;
        for (int i = (int)d.size() - 1; i >= 0; --i) v = v * BASE + d[i];
        return sign * v;
    }
};

struct Opt { int co; u128 w0, w1; };
struct SVar {
    vector<i128> vec;
    vector<Opt> opts;
    int min_c, max_c;
};

// Shared exact rational RREF + connected-component + DFS parity counter
static u128 solve_linear_parity_system(
    const vector<pair<vector<i128>, bool>>& items, int deg, int target_par
) {
    u128 zw0 = 1, zw1 = 0;
    map<vector<i128>, vector<pair<int, bool>>> groups;
    for (const auto& [v, is_pair] : items) {
        bool allz = true;
        for (i128 x : v) if (x != 0) { allz = false; break; }
        if (allz) {
            u128 w0 = is_pair ? 2 : 1;
            u128 w1 = is_pair ? 2 : 1;
            u128 n0 = zw0 * w0 + zw1 * w1;
            u128 n1 = zw0 * w1 + zw1 * w0;
            zw0 = n0; zw1 = n1;
            continue;
        }
        vector<i128> neg(deg);
        for (int i = 0; i < deg; ++i) neg[i] = -v[i];
        if (neg < v) groups[neg].push_back({-1, is_pair});
        else groups[v].push_back({+1, is_pair});
    }

    vector<SVar> vars;
    for (auto& [canon, lst] : groups) {
        map<pair<int, int>, u128> st;
        st[{0, 0}] = 1;
        for (auto [sgn, is_pair] : lst) {
            map<pair<int, int>, u128> nst;
            vector<tuple<int, int, int>> ch;
            if (is_pair) ch = {{0, 1, 0}, {1, 2, 1}, {2, 1, 0}};
            else ch = {{0, 1, 0}, {1, 1, 1}};
            for (auto& [kp, w] : st) {
                for (auto [dc, dw, dp] : ch) {
                    nst[{kp.first + sgn * dc, kp.second ^ dp}] += w * (u128)dw;
                }
            }
            st.swap(nst);
        }
        map<int, pair<u128, u128>> byc;
        for (auto& [kp, w] : st) {
            if (kp.second == 0) byc[kp.first].first += w;
            else byc[kp.first].second += w;
        }
        SVar sv;
        sv.vec = canon;
        sv.min_c = 1000000000;
        sv.max_c = -1000000000;
        for (auto& [co, wp] : byc) {
            sv.opts.push_back({co, wp.first, wp.second});
            sv.min_c = min(sv.min_c, co);
            sv.max_c = max(sv.max_c, co);
        }
        vars.push_back(std::move(sv));
    }

    int m = (int)vars.size();
    if (m == 0) return (target_par == 0) ? zw0 : zw1;

    // Sort LARGEST option-count variables to the left so pivots absorb them cleanly!
    sort(vars.begin(), vars.end(), [](const SVar& a, const SVar& b) {
        return a.opts.size() > b.opts.size();
    });

    vector<vector<Frac>> mat(deg, vector<Frac>(m));
    for (int r = 0; r < deg; ++r)
        for (int c = 0; c < m; ++c)
            mat[r][c] = Frac(vars[c].vec[r], 1);

    vector<int> piv_cols;
    vector<bool> is_piv(m, false);
    int r = 0;
    for (int c = 0; c < m && r < deg; ++c) {
        int sel = -1;
        for (int i = r; i < deg; ++i) if (!mat[i][c].is_zero()) { sel = i; break; }
        if (sel == -1) continue;
        swap(mat[r], mat[sel]);
        Frac inv = Frac(1, 1) / mat[r][c];
        for (int j = c; j < m; ++j) mat[r][j] = mat[r][j] * inv;
        for (int i = 0; i < deg; ++i) {
            if (i != r && !mat[i][c].is_zero()) {
                Frac f = mat[i][c];
                for (int j = c; j < m; ++j) mat[i][j] = mat[i][j] - f * mat[r][j];
            }
        }
        piv_cols.push_back(c);
        is_piv[c] = true;
        ++r;
    }

    vector<int> free_cols;
    for (int c = 0; c < m; ++c) if (!is_piv[c]) free_cols.push_back(c);
    int df = (int)free_cols.size();

    // Scale each pivot row to integer matrix A_all
    vector<i128> row_lcm(r, 1);
    vector<vector<i128>> A_all(r, vector<i128>(df, 0));
    for (int i = 0; i < r; ++i) {
        i128 L = 1;
        for (int u = 0; u < df; ++u) {
            i128 den = mat[i][free_cols[u]].d;
            L = (L / gcd128(L, den)) * den;
        }
        row_lcm[i] = L;
        for (int u = 0; u < df; ++u) {
            Frac f = Frac(0, 1) - mat[i][free_cols[u]];
            A_all[i][u] = f.n * (L / f.d);
        }
    }

    // Decompose into connected components in the bipartite (pivot rows x free cols) incidence graph!
    // Unconnected components multiply independently over parity counts (w0, w1).
    u128 tot0 = zw0, tot1 = zw1;

    // First handle any pivot rows with NO nonzero free_cols (must allow co == 0!)
    vector<bool> row_vis(r, false), col_vis(df, false);
    for (int i = 0; i < r; ++i) {
        bool any = false;
        for (int u = 0; u < df; ++u) if (A_all[i][u] != 0) { any = true; break; }
        if (!any) {
            row_vis[i] = true;
            const auto& pv = vars[piv_cols[i]];
            u128 w0 = 0, w1 = 0;
            for (const auto& o : pv.opts) if (o.co == 0) { w0 = o.w0; w1 = o.w1; break; }
            if (w0 == 0 && w1 == 0) return 0;
            u128 n0 = tot0 * w0 + tot1 * w1;
            u128 n1 = tot0 * w1 + tot1 * w0;
            tot0 = n0; tot1 = n1;
        }
    }

    for (int start_u = 0; start_u < df; ++start_u) {
        if (col_vis[start_u]) continue;
        vector<int> c_rows, c_cols;
        queue<pair<int, int>> q; // (0 = col, 1 = row)
        col_vis[start_u] = true;
        q.push({0, start_u});
        while (!q.empty()) {
            auto [kind, idx] = q.front();
            q.pop();
            if (kind == 0) {
                c_cols.push_back(idx);
                for (int i = 0; i < r; ++i) {
                    if (!row_vis[i] && A_all[i][idx] != 0) {
                        row_vis[i] = true;
                        q.push({1, i});
                    }
                }
            } else {
                c_rows.push_back(idx);
                for (int u = 0; u < df; ++u) {
                    if (!col_vis[u] && A_all[idx][u] != 0) {
                        col_vis[u] = true;
                        q.push({0, u});
                    }
                }
            }
        }

        // Order component free columns ascending by opts.size() (smallest branching first!)
        sort(c_cols.begin(), c_cols.end(), [&](int a, int b) {
            return vars[free_cols[a]].opts.size() < vars[free_cols[b]].opts.size();
        });

        int cr = (int)c_rows.size();
        int cd = (int)c_cols.size();
        vector<vector<i128>> A(cr, vector<i128>(cd, 0));
        for (int ii = 0; ii < cr; ++ii)
            for (int uu = 0; uu < cd; ++uu)
                A[ii][uu] = A_all[c_rows[ii]][c_cols[uu]];

        vector<vector<i128>> rem_min(cr, vector<i128>(cd + 1, 0));
        vector<vector<i128>> rem_max(cr, vector<i128>(cd + 1, 0));
        for (int ii = 0; ii < cr; ++ii) {
            for (int uu = cd - 1; uu >= 0; --uu) {
                i128 coef = A[ii][uu];
                const auto& fv = vars[free_cols[c_cols[uu]]];
                i128 lo_add = (coef >= 0) ? coef * fv.min_c : coef * fv.max_c;
                i128 hi_add = (coef >= 0) ? coef * fv.max_c : coef * fv.min_c;
                rem_min[ii][uu] = rem_min[ii][uu + 1] + lo_add;
                rem_max[ii][uu] = rem_max[ii][uu + 1] + hi_add;
            }
        }

        struct FastPiv {
            i128 L;
            int min_c, max_c;
            vector<pair<u128, u128>> by_off;
            vector<uint8_t> valid;
        };
        vector<FastPiv> fpivs(cr);
        for (int ii = 0; ii < cr; ++ii) {
            const auto& pv = vars[piv_cols[c_rows[ii]]];
            fpivs[ii].L = row_lcm[c_rows[ii]];
            fpivs[ii].min_c = pv.min_c;
            fpivs[ii].max_c = pv.max_c;
            int span = pv.max_c - pv.min_c + 1;
            fpivs[ii].by_off.assign(span, {0, 0});
            fpivs[ii].valid.assign(span, 0);
            for (const auto& o : pv.opts) {
                fpivs[ii].by_off[o.co - pv.min_c] = {o.w0, o.w1};
                fpivs[ii].valid[o.co - pv.min_c] = 1;
            }
        }

        vector<vector<int>> done_at(cd + 1);
        for (int ii = 0; ii < cr; ++ii) {
            int last_u = -1;
            for (int uu = 0; uu < cd; ++uu) if (A[ii][uu] != 0) last_u = uu;
            done_at[last_u + 1].push_back(ii);
        }

        u128 ans0 = 0, ans1 = 0;
        vector<i128> psum(cr, 0);
        auto dfs = [&](auto& self, int u, u128 w0, u128 w1) -> void {
            for (int ii : done_at[u]) {
                const auto& fp = fpivs[ii];
                if (psum[ii] % fp.L != 0) return;
                i128 co = psum[ii] / fp.L;
                if (co < fp.min_c || co > fp.max_c || !fp.valid[co - fp.min_c]) return;
                auto wp = fp.by_off[co - fp.min_c];
                u128 nw0 = w0 * wp.first + w1 * wp.second;
                u128 nw1 = w0 * wp.second + w1 * wp.first;
                w0 = nw0; w1 = nw1;
                if (w0 == 0 && w1 == 0) return;
            }
            if (u == cd) {
                ans0 += w0;
                ans1 += w1;
                return;
            }
            const auto& fv = vars[free_cols[c_cols[u]]];
            for (const auto& o : fv.opts) {
                u128 nw0 = w0 * o.w0 + w1 * o.w1;
                u128 nw1 = w0 * o.w1 + w1 * o.w0;
                if (nw0 == 0 && nw1 == 0) continue;
                bool ok = true;
                for (int ii = 0; ii < cr; ++ii) {
                    if (A[ii][u] == 0 && psum[ii] + rem_max[ii][u + 1] >= fpivs[ii].min_c * fpivs[ii].L
                        && psum[ii] + rem_min[ii][u + 1] <= fpivs[ii].max_c * fpivs[ii].L) continue;
                    i128 ns = psum[ii] + A[ii][u] * o.co;
                    if (ns + rem_max[ii][u + 1] < fpivs[ii].min_c * fpivs[ii].L ||
                        ns + rem_min[ii][u + 1] > fpivs[ii].max_c * fpivs[ii].L) {
                        ok = false;
                        break;
                    }
                }
                if (!ok) continue;
                for (int ii = 0; ii < cr; ++ii) psum[ii] += A[ii][u] * o.co;
                self(self, u + 1, nw0, nw1);
                for (int ii = 0; ii < cr; ++ii) psum[ii] -= A[ii][u] * o.co;
            }
        };

        dfs(dfs, 0, 1, 0);
        u128 ntot0 = tot0 * ans0 + tot1 * ans1;
        u128 ntot1 = tot0 * ans1 + tot1 * ans0;
        tot0 = ntot0;
        tot1 = ntot1;
        if (tot0 == 0 && tot1 == 0) return 0;
    }

    return (target_par == 0) ? tot0 : tot1;
}

// =========================================================================
// Solver A: Complex Cyclotomic Field Q(zeta_{2n}) = Q[z] / (Phi_{2n}(z))
// =========================================================================
static vector<int> phi_poly(int N) {
    auto mul = [](const vector<int>& a, const vector<int>& b) {
        vector<int> c(a.size() + b.size() - 1, 0);
        for (size_t i = 0; i < a.size(); ++i)
            if (a[i]) for (size_t j = 0; j < b.size(); ++j) c[i + j] += a[i] * b[j];
        return c;
    };
    auto divp = [](vector<int> a, const vector<int>& b) {
        int db = (int)b.size() - 1;
        vector<int> q((int)a.size() - db, 0);
        for (int i = (int)a.size() - 1; i >= db; --i) {
            int c = a[i];
            q[i - db] = c;
            if (c) for (int j = 0; j <= db; ++j) a[i - db + j] -= c * b[j];
        }
        return q;
    };
    auto mu = [](int m) {
        int res = 1, t = m;
        for (int p = 2; p * p <= t; ++p) {
            if (t % p == 0) {
                t /= p;
                if (t % p == 0) return 0;
                res = -res;
            }
        }
        return (t > 1) ? -res : res;
    };
    vector<int> num = {1}, den = {1};
    for (int d = 1; d <= N; ++d) {
        if (N % d == 0) {
            int m = mu(N / d);
            if (m != 0) {
                vector<int> fac(d + 1, 0);
                fac[0] = -1; fac[d] = 1;
                if (m == 1) num = mul(num, fac);
                else den = mul(den, fac);
            }
        }
    }
    return divp(num, den);
}

static u128 solve_a_cyclotomic(int n) {
    int N = 2 * n;
    auto phi = phi_poly(N);
    int deg = (int)phi.size() - 1;
    auto cos_vec = [&](int k) {
        vector<i128> v(N, 0);
        v[(k % N + N) % N] += 1;
        v[((-k) % N + N) % N] += 1;
        for (int i = N - 1; i >= deg; --i) {
            i128 c = v[i];
            if (c) for (int j = 0; j <= deg; ++j) v[i - deg + j] -= c * phi[j];
        }
        v.resize(deg);
        return v;
    };
    vector<pair<vector<i128>, bool>> odd_items, even_items;
    odd_items.push_back({cos_vec(0), false});
    if (n % 2 == 0) odd_items.push_back({cos_vec(n), false});
    for (int j = 1; j < (n + 1) / 2; ++j) odd_items.push_back({cos_vec(2 * j), true});
    if (n % 2 == 1) even_items.push_back({cos_vec(n), false});
    for (int j = 0; j < n / 2; ++j) even_items.push_back({cos_vec(2 * j + 1), true});
    return solve_linear_parity_system(odd_items, deg, 1) + solve_linear_parity_system(even_items, deg, 0);
}

// =========================================================================
// Solver B: Real Chebyshev Algebraic Field Q(2*cos(pi/n)) = Q[t]/(Psi_{2n}(t))
// Dimension = phi(2n)/2 (HALF the degree of Solver A; zero complex roots).
// =========================================================================
static vector<BigInt> cheb_c(int m) {
    if (m == 0) return {BigInt(2)};
    if (m == 1) return {BigInt(0), BigInt(1)};
    vector<BigInt> p0 = {BigInt(2)}, p1 = {BigInt(0), BigInt(1)};
    for (int k = 2; k <= m; ++k) {
        vector<BigInt> nx(k + 1, BigInt(0));
        for (int i = 0; i < (int)p1.size(); ++i) nx[i + 1] = nx[i + 1] + p1[i];
        for (int i = 0; i < (int)p0.size(); ++i) nx[i] = nx[i] - p0[i];
        p0.swap(p1);
        p1.swap(nx);
    }
    return p1;
}

static vector<BigInt> poly_div_exact_big(vector<BigInt> a, const vector<BigInt>& b) {
    int db = (int)b.size() - 1;
    assert(!b.back().is_zero()); // assume monic (b.back() == 1)
    vector<BigInt> q((int)a.size() - db, BigInt(0));
    for (int i = (int)a.size() - 1; i >= db; --i) {
        BigInt c = a[i];
        q[i - db] = c;
        if (!c.is_zero()) {
            for (int j = 0; j <= db; ++j) a[i - db + j] = a[i - db + j] - c * b[j];
        }
    }
    for (const auto& rem : a) assert(rem.is_zero());
    return q;
}

static vector<BigInt> poly_sqrt_monic_big(const vector<BigInt>& p) {
    int deg = (int)p.size() - 1;
    assert(deg % 2 == 0);
    int d = deg / 2;
    vector<BigInt> r(d + 1, BigInt(0));
    r[d] = BigInt(1);
    for (int k = d - 1; k >= 0; --k) {
        // coeff of t^(d + k) in r^2 is 2*r[d]*r[k] + sum_{i+j=d+k, k < i,j < d} r[i]*r[j]
        BigInt s = p[d + k];
        for (int i = k + 1; i < d; ++i) {
            int j = d + k - i;
            if (j > k && j < d) s = s - r[i] * r[j];
        }
        // Divide s by 2 exactly using decimal BigInt multiplication by 5? No: check last digit / simple half!
        // Since r[k] is guaranteed integer, do exact halving in BigInt:
        assert(s.sign == 0 || (s.d[0] % 2 == 0));
        BigInt h;
        h.sign = s.sign;
        h.d.assign(s.d.size(), 0);
        uint64_t rem = 0;
        for (int i = (int)s.d.size() - 1; i >= 0; --i) {
            uint64_t cur = rem * BigInt::BASE + s.d[i];
            h.d[i] = (uint32_t)(cur / 2);
            rem = cur % 2;
        }
        h.trim();
        r[k] = h;
    }
    return r;
}

static map<int, vector<BigInt>> psi_cache;
static const vector<BigInt>& get_psi_poly(int m) {
    auto it = psi_cache.find(m);
    if (it != psi_cache.end()) return it->second;
    assert(m >= 3);
    vector<BigInt> f = cheb_c(m);
    f[0] = f[0] - BigInt(2);
    if (m % 2 == 1) {
        f = poly_div_exact_big(f, {BigInt(-2), BigInt(1)}); // (t - 2)
    } else {
        f = poly_div_exact_big(f, {BigInt(-4), BigInt(0), BigInt(1)}); // (t^2 - 4)
    }
    vector<BigInt> q = poly_sqrt_monic_big(f);
    for (int d = 3; d < m; ++d) {
        if (m % d == 0) {
            q = poly_div_exact_big(q, get_psi_poly(d));
        }
    }
    psi_cache[m] = std::move(q);
    return psi_cache[m];
}

static u128 solve_b_chebyshev(int n) {
    int N = 2 * n;
    const auto& psi_big = get_psi_poly(N);
    int deg = (int)psi_big.size() - 1;
    vector<i128> psi(deg + 1);
    for (int i = 0; i <= deg; ++i) psi[i] = psi_big[i].to_i128();

    auto cheb_vec = [&](int k) {
        auto ck_big = cheb_c(k);
        vector<i128> v(max((int)ck_big.size(), deg), 0);
        for (size_t i = 0; i < ck_big.size(); ++i) v[i] = ck_big[i].to_i128();
        for (int i = (int)v.size() - 1; i >= deg; --i) {
            i128 c = v[i];
            if (c) for (int j = 0; j <= deg; ++j) v[i - deg + j] -= c * psi[j];
        }
        v.resize(deg);
        return v;
    };

    vector<pair<vector<i128>, bool>> odd_items, even_items;
    odd_items.push_back({cheb_vec(0), false});
    if (n % 2 == 0) odd_items.push_back({cheb_vec(n), false});
    for (int j = 1; j < (n + 1) / 2; ++j) odd_items.push_back({cheb_vec(2 * j), true});
    if (n % 2 == 1) even_items.push_back({cheb_vec(n), false});
    for (int j = 0; j < n / 2; ++j) even_items.push_back({cheb_vec(2 * j + 1), true});
    return solve_linear_parity_system(odd_items, deg, 1) + solve_linear_parity_system(even_items, deg, 0);
}

int main() {
    const int MAX_N = 90;
    const string out_path = "/home/antigravity/erdos_straus_lab/discoveries/a392387_results.txt";
    ofstream fout(out_path);
    assert(fout.is_open());

    auto ts = chrono::steady_clock::now();
    for (int n = 2; n <= MAX_N; ++n) {
        auto t0 = chrono::steady_clock::now();
        u128 b = solve_b_chebyshev(n);
        if (n <= 86) {
            u128 a = solve_a_cyclotomic(n);
            assert(a == b);
        }
        if (n - 2 < (int)OEIS_A392387.size()) {
            assert(b == (u128)OEIS_A392387[n - 2]);
        }
        fout << n << " " << u128_str(b) << "\n";
        double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
        double tot = chrono::duration<double>(chrono::steady_clock::now() - ts).count();
        if (n <= 15 || n % 10 == 0 || n >= 74 || dt > 0.2) {
            cout << "A392387(" << n << ") = " << u128_str(b) << "  [dt=" << dt << "s, tot=" << tot << "s]\n" << flush;
        }
        if (tot > 45.0) break;
    }
    fout.close();
    double tot = chrono::duration<double>(chrono::steady_clock::now() - ts).count();
    cout << "DONE A392387 dual-verified in " << tot << "s -> " << out_path << "\n";
    return 0;
}
