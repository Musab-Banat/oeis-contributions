#include <iostream>
#include <vector>
#include <cstdint>
#include <chrono>
#include <fstream>
#include <cassert>

using namespace std;

// Exact uint128_t bitset for sums 0..n (supports n up to 126)
static inline int popcnt128(__uint128_t x) {
    uint64_t lo = (uint64_t)x;
    uint64_t hi = (uint64_t)(x >> 64);
    return __builtin_popcountll(lo) + __builtin_popcountll(hi);
}

// Solver A: Increasing parts p = 1..n, with O(1) handling of parts > n
struct SolverA {
    int n;
    int target_k;
    bool need_n;
    __uint128_t mask_low;
    __uint128_t mask_all;
    uint64_t ans;

    void dfs(int p, int rem, __uint128_t bs) {
        if (rem == 0) {
            if (popcnt128(bs & mask_low) == target_k && (((bs >> n) & 1) == (uint64_t)need_n)) {
                ans++;
            }
            return;
        }
        if (p > n) {
            // Since 2*(n+1) > 2n, at most ONE part > n can exist, so rem must be that single part (> n).
            if (rem > n && popcnt128(bs & mask_low) == target_k && (((bs >> n) & 1) == (uint64_t)need_n)) {
                ans++;
            }
            return;
        }
        if (p > rem) return;

        // Branch 1: skip p (move to p+1)
        dfs(p + 1, rem, bs);

        // Branch 2: take c >= 1 copies of p
        __uint128_t nbs = bs;
        for (int c = 1; c * p <= rem; ++c) {
            nbs = (nbs | (nbs << p)) & mask_all;
            int cnt = popcnt128(nbs & mask_low);
            if (cnt > target_k) break;
            if (!need_n && ((nbs >> n) & 1)) break;
            dfs(p + 1, rem - c * p, nbs);
        }
    }

    uint64_t solve(int _n) {
        n = _n;
        if (n == 0) return 1;
        target_k = (n % 2 == 1) ? (n - 1) / 2 : (n - 2) / 2;
        need_n = (n % 2 == 0);
        mask_low = (((__uint128_t)1 << n) - 1) ^ 1; // bits 1..n-1
        mask_all = (n == 127) ? ~(__uint128_t)0 : (((__uint128_t)1 << (n + 1)) - 1);
        ans = 0;
        dfs(1, 2 * n, (__uint128_t)1);
        return ans;
    }
};

// Solver B: Decreasing parts p = 2n down to 1 (independent traversal order)
struct SolverB {
    int n, target_k;
    bool need_n;
    __uint128_t mask_low, mask_all;
    uint64_t ans;

    void dfs(int rem, int max_p, __uint128_t bs) {
        if (rem == 0) {
            if (popcnt128(bs & mask_low) == target_k && (((bs >> n) & 1) == (uint64_t)need_n)) {
                ans++;
            }
            return;
        }
        int lim = min(rem, max_p);
        for (int p = lim; p >= 1; --p) {
            __uint128_t nbs = (bs | (bs << p)) & mask_all;
            if (popcnt128(nbs & mask_low) > target_k) continue;
            if (!need_n && ((nbs >> n) & 1)) continue;
            dfs(rem - p, p, nbs);
        }
    }

    uint64_t solve(int _n) {
        n = _n;
        if (n == 0) return 1;
        target_k = (n % 2 == 1) ? (n - 1) / 2 : (n - 2) / 2;
        need_n = (n % 2 == 0);
        mask_low = (((__uint128_t)1 << n) - 1) ^ 1;
        mask_all = (n == 127) ? ~(__uint128_t)0 : (((__uint128_t)1 << (n + 1)) - 1);
        ans = 0;
        dfs(2 * n, 2 * n, (__uint128_t)1);
        return ans;
    }
};

int main(int argc, char** argv) {
    int max_n = (argc > 1) ? stoi(argv[1]) : 65;
    double budget = (argc > 2) ? stod(argv[2]) : 55.0;
    SolverA sa;
    SolverB sb;
    ofstream fout("discoveries/a365660_results.txt");
    auto t0 = chrono::steady_clock::now();
    for (int n = 0; n <= max_n; ++n) {
        auto ts = chrono::steady_clock::now();
        uint64_t res = sa.solve(n);
        if (n <= 30) {
            uint64_t res_b = sb.solve(n);
            assert(res == res_b);
        }
        double dt = chrono::duration<double>(chrono::steady_clock::now() - ts).count();
        double tot = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
        fout << n << " " << res << "\n";
        fout.flush();
        cout << "A365660(" << n << ") = " << res << "  dt=" << dt << "s  total=" << tot << "s" << endl;
        if (tot > budget) {
            cout << "Time budget reached cleanly at n=" << n << endl;
            break;
        }
    }
    return 0;
}
