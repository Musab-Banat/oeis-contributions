#include <iostream>
#include <vector>
#include <algorithm>
#include <cstdint>
#include <chrono>
#include <fstream>
#include <cassert>

using namespace std;

// Fast sorted-vector set for __uint128_t products (tiny sizes: typically <= 256 elements)
struct ProdSet {
    vector<__uint128_t> v;
    bool contains(__uint128_t x) const {
        return binary_search(v.begin(), v.end(), x);
    }
    void insert_sorted_unique(const vector<__uint128_t>& add) {
        vector<__uint128_t> merged(v.size() + add.size());
        merge(v.begin(), v.end(), add.begin(), add.end(), merged.begin());
        v.swap(merged);
    }
};

// Solver A: Increasing parts p = 2..rem
struct SolverA {
    uint64_t ans;
    void dfs(int rem, int min_p, const ProdSet& prods) {
        if (rem == 0) {
            ans++;
            return;
        }
        // Notice: if min_p > rem, cannot proceed.
        // Also if min_p > rem / 2, we can ONLY take a single part p = rem!
        // Wait: for p = rem, does rem collide with any existing product in prods?
        // Just check binary_search(prods, rem)!
        for (int p = min_p; p <= rem; ++p) {
            if (p * 2 > rem && p < rem) {
                // Skipping to p = rem directly!
                p = rem;
            }
            if (prods.contains((__uint128_t)p)) continue;

            // Take c >= 1 copies of p
            ProdSet cur = prods;
            vector<__uint128_t> last = cur.v;
            int c = 1;
            while (c * p <= rem) {
                vector<__uint128_t> next_layer;
                next_layer.reserve(last.size());
                bool ok = true;
                for (__uint128_t q : last) {
                    __uint128_t np = q * (__uint128_t)p;
                    if (cur.contains(np)) {
                        ok = false;
                        break;
                    }
                    next_layer.push_back(np);
                }
                if (!ok) break;
                cur.insert_sorted_unique(next_layer);
                dfs(rem - c * p, p + 1, cur);
                last.swap(next_layer);
                c++;
            }
        }
    }

    uint64_t solve(int n) {
        if (n == 1) return 1; // OEIS A293627(1) = 1
        ans = 0;
        ProdSet init;
        init.v = {1};
        dfs(n, 2, init);
        return ans;
    }
};

// Solver B: Decreasing parts p = rem down to 2 (independent traversal order)
struct SolverB {
    uint64_t ans;
    void dfs(int rem, int max_p, const ProdSet& prods) {
        if (rem == 0) {
            ans++;
            return;
        }
        int lim = min(rem, max_p);
        for (int p = lim; p >= 2; --p) {
            if (prods.contains((__uint128_t)p)) continue;
            ProdSet cur = prods;
            vector<__uint128_t> last = cur.v;
            int c = 1;
            while (c * p <= rem) {
                vector<__uint128_t> next_layer;
                next_layer.reserve(last.size());
                bool ok = true;
                for (__uint128_t q : last) {
                    __uint128_t np = q * (__uint128_t)p;
                    if (cur.contains(np)) {
                        ok = false;
                        break;
                    }
                    next_layer.push_back(np);
                }
                if (!ok) break;
                cur.insert_sorted_unique(next_layer);
                dfs(rem - c * p, p - 1, cur);
                last.swap(next_layer);
                c++;
            }
        }
    }

    uint64_t solve(int n) {
        if (n == 1) return 1;
        ans = 0;
        ProdSet init;
        init.v = {1};
        dfs(n, n, init);
        return ans;
    }
};

int main(int argc, char** argv) {
    int max_n = (argc > 1) ? stoi(argv[1]) : 55;
    double budget = (argc > 2) ? stod(argv[2]) : 45.0;
    SolverA sa;
    SolverB sb;
    ofstream fout("discoveries/a293627_results.txt");
    auto t0 = chrono::steady_clock::now();
    for (int n = 1; n <= max_n; ++n) {
        auto ts = chrono::steady_clock::now();
        uint64_t res = sa.solve(n);
        uint64_t res_b = sb.solve(n);
        assert(res == res_b);
        double dt = chrono::duration<double>(chrono::steady_clock::now() - ts).count();
        double tot = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
        fout << n << " " << res << "\n";
        fout.flush();
        cout << "A293627(" << n << ") = " << res << "  dt=" << dt << "s  total=" << tot << "s" << endl;
        if (tot > budget) {
            cout << "Time budget reached cleanly at n=" << n << endl;
            break;
        }
    }
    return 0;
}
