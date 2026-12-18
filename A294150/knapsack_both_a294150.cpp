#include <algorithm>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>

using namespace std;
using u64 = uint64_t;
using u128 = __uint128_t;

// OEIS A294150 published terms for n = 1..22 (Gus Wiseman, Oct 23 2017)
static const vector<u64> OEIS_A294150 = {
    1, 1, 1, 2, 2, 4, 4, 6, 8, 10, 12, 13, 20, 20, 29, 30, 41, 41, 56, 53, 81, 75
};

// Solver A: Descending part sizes (rem >= x >= 2) with O(1) u128 bitset subset-sum tracking
// and sorted u64 subset-product merge arrays.
static u64 solve_a_desc(int n) {
    assert(n >= 1 && n <= 126);
    if (n == 1) return 1;
    u64 ans = 0;
    vector<u64> prods = {1ULL};

    auto dfs = [&](auto& self, int rem, int max_x, u128 smask, const vector<u64>& P) -> void {
        if (rem == 0) {
            ++ans;
            return;
        }
        int cap = min(rem, max_x);
        for (int x = cap; x >= 2; --x) {
            int max_c = rem / x;
            u128 cur_s = smask;
            u128 lay_s = smask;
            vector<u64> cur_p = P;
            vector<u64> lay_p = P;
            for (int c = 1; c <= max_c; ++c) {
                u128 nls = lay_s << x;
                if (cur_s & nls) break;
                cur_s |= nls;
                lay_s = nls;

                vector<u64> nlp;
                nlp.reserve(lay_p.size());
                bool ok = true;
                for (u64 v : lay_p) {
                    u128 wide = (u128)v * (u128)x;
                    assert(wide <= (u128)UINT64_MAX);
                    u64 nv = (u64)wide;
                    if (binary_search(cur_p.begin(), cur_p.end(), nv)) {
                        ok = false;
                        break;
                    }
                    nlp.push_back(nv);
                }
                if (!ok) break;

                vector<u64> mp(cur_p.size() + nlp.size());
                merge(cur_p.begin(), cur_p.end(), nlp.begin(), nlp.end(), mp.begin());
                cur_p.swap(mp);
                lay_p.swap(nlp);

                self(self, rem - c * x, x - 1, cur_s, cur_p);
            }
        }
    };

    dfs(dfs, n, n, (u128)1, prods);
    return ans;
}

// Solver B: Strictly independent ascending part sizes (2 <= min_x <= x <= rem)
// using explicit sorted vectors for BOTH subset sums and subset products (u128).
static u64 solve_b_asc(int n) {
    if (n == 1) return 1;
    u64 ans = 0;
    vector<u64> sums = {0ULL};
    vector<u128> prods = {(u128)1};

    auto dfs = [&](auto& self, int rem, int min_x, const vector<u64>& S, const vector<u128>& P) -> void {
        if (rem == 0) {
            ++ans;
            return;
        }
        for (int x = min_x; x <= rem; ++x) {
            int max_c = rem / x;
            vector<u64> cur_s = S, lay_s = S;
            vector<u128> cur_p = P, lay_p = P;
            for (int c = 1; c <= max_c; ++c) {
                vector<u64> nls;
                nls.reserve(lay_s.size());
                bool ok = true;
                for (u64 v : lay_s) {
                    u64 nv = v + (u64)x;
                    if (binary_search(cur_s.begin(), cur_s.end(), nv)) {
                        ok = false;
                        break;
                    }
                    nls.push_back(nv);
                }
                if (!ok) break;

                vector<u128> nlp;
                nlp.reserve(lay_p.size());
                for (u128 v : lay_p) {
                    u128 nv = v * (u128)x;
                    if (binary_search(cur_p.begin(), cur_p.end(), nv)) {
                        ok = false;
                        break;
                    }
                    nlp.push_back(nv);
                }
                if (!ok) break;

                vector<u64> ms(cur_s.size() + nls.size());
                merge(cur_s.begin(), cur_s.end(), nls.begin(), nls.end(), ms.begin());
                cur_s.swap(ms);

                vector<u128> mp(cur_p.size() + nlp.size());
                merge(cur_p.begin(), cur_p.end(), nlp.begin(), nlp.end(), mp.begin());
                cur_p.swap(mp);

                lay_s.swap(nls);
                lay_p.swap(nlp);

                self(self, rem - c * x, x + 1, cur_s, cur_p);
            }
        }
    };

    dfs(dfs, n, 2, sums, prods);
    return ans;
}

int main() {
    const int MAX_N = 88;
    const string out_path = "/home/antigravity/erdos_straus_lab/discoveries/a294150_results.txt";
    ofstream fout(out_path);
    assert(fout.is_open());

    auto ts = chrono::steady_clock::now();
    for (int n = 1; n <= MAX_N; ++n) {
        u64 a = solve_a_desc(n);
        if (n <= 85) {
            u64 b = solve_b_asc(n);
            assert(a == b);
        }
        if (n <= (int)OEIS_A294150.size()) {
            assert(a == OEIS_A294150[n - 1]);
        }
        fout << n << " " << a << "\n";
        if (n <= 22 || n % 10 == 0 || n >= 80) {
            double tot = chrono::duration<double>(chrono::steady_clock::now() - ts).count();
            cout << "A294150(" << n << ") = " << a << "  [tot=" << tot << "s]\n" << flush;
        }
    }
    fout.close();
    double tot = chrono::duration<double>(chrono::steady_clock::now() - ts).count();
    cout << "DONE A294150 n=1.." << MAX_N << " dual-verified in " << tot << "s -> " << out_path << "\n";
    return 0;
}
