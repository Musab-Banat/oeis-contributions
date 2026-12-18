// Exact Dual-Method Implicit Hitting-Set Solver for OEIS A390393 (Erdos Problem #300):
//   a(n) = max size of a subset A of {1..n} such that sum_{k in S} 1/k != 1
//          for all nonempty subsets S of A.
//
// Method 1 (Solver A): Lazy implicit hitting-set branch-and-bound with:
//   - Fast flat-vector p-adic valuation-peeling subset-sum-1 oracle returning a
//     MINIMUM-CARDINALITY obstruction S subset A summing to 1.
//   - Unit propagation (forced deletion), disjoint-obstruction packing bound,
//     shortest-candidate branching sorted by uncovered frequency descending, and
//     warm-start from n-1 optimal deletion set.
// Method 2 (Solver B): Reversed prime tie-break in the p-adic oracle, ascending-value
//   branching order, and a fresh empty obstruction pool for independent re-verification
//   of all witness sets AND all UNSAT jump steps a(n) == a(n-1).

#include <omp.h>

#include <algorithm>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using i64 = int64_t;
using i128 = __int128_t;
using u128 = __uint128_t;

static int popcount128(u128 m) {
    return __builtin_popcountll((uint64_t)m) + __builtin_popcountll((uint64_t)(m >> 64));
}

static int ctz128(u128 m) {
    uint64_t lo = (uint64_t)m;
    if (lo) return __builtin_ctzll(lo);
    return 64 + __builtin_ctzll((uint64_t)(m >> 64));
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

static i128 lcm128(i128 a, i128 b) {
    if (a == 0 || b == 0) return 0;
    i128 q = a / gcd128(a, b);
    if (q > ((i128)1000000000000000LL) / b) throw std::overflow_error("Oracle LCM overflow");
    return q * b;
}

static int vp(i128 x, int p) {
    int c = 0;
    while (x % p == 0) {
        x /= p;
        ++c;
    }
    return c;
}

static void add_primes(i128 x, std::vector<int>& out) {
    for (int f = 2; (i128)f * f <= x; f += (f == 2 ? 1 : 2)) {
        if (x % f == 0) {
            out.push_back(f);
            while (x % f == 0) x /= f;
        }
    }
    if (x > 1) out.push_back((int)x);
}

struct OracleState {
    i64 num;
    int len;
    u128 mask;
};

static void dedup_min_len(std::vector<OracleState>& v) {
    std::sort(v.begin(), v.end(), [](const OracleState& a, const OracleState& b) {
        if (a.num != b.num) return a.num < b.num;
        return a.len < b.len;
    });
    size_t w = 0;
    for (size_t i = 0; i < v.size(); ++i) {
        if (w == 0 || v[i].num != v[w - 1].num) {
            v[w++] = v[i];
        }
    }
    v.resize(w);
}

static bool verify_sum1_mask(u128 mask, int n) {
    i128 num = 0, den = 1;
    for (int x = 2; x <= n; ++x) {
        if ((mask >> x) & 1) {
            i128 nnum = num * x + den;
            i128 nden = den * x;
            i128 g = gcd128(nnum, nden);
            num = nnum / g;
            den = nden / g;
        }
    }
    return num == 1 && den == 1;
}

// Returns a minimum-cardinality subset S subset avail_mask summing to 1, or 0 if none exists.
static u128 padic_min_subset_sum_1(u128 avail_mask, int n, bool rev_tie) {
    std::vector<int> rem;
    rem.reserve(n);
    for (int x = 2; x <= n; ++x)
        if ((avail_mask >> x) & 1) rem.push_back(x);

    i128 D = 1;
    std::vector<OracleState> dp = {{0, 0, (u128)0}};

    while (!rem.empty() || D > 1) {
        std::vector<int> primes;
        add_primes(D, primes);
        for (int d : rem) add_primes(d, primes);
        std::sort(primes.begin(), primes.end());
        primes.erase(std::unique(primes.begin(), primes.end()), primes.end());

        bool has_best = false;
        int best_cat = 0, best_len = 0, best_p = 0, best_e = 0, best_e2 = 0;
        i128 best_m1 = 0, best_m2 = 0, best_Dnew = 0, best_LS = 0;
        std::vector<int> best_S;

        for (int p : primes) {
            int e = vp(D, p);
            for (int d : rem) e = std::max(e, vp(d, p));
            std::vector<int> S;
            int e2 = 0;
            bool D_has = (vp(D, p) == e);
            if (!D_has) e2 = std::max(e2, vp(D, p));
            for (int d : rem) {
                int v = vp(d, p);
                if (v == e) S.push_back(d);
                else e2 = std::max(e2, v);
            }
            i128 step = 1;
            for (int t = 0; t < e - e2; ++t) step *= p;

            int cat = D_has ? 1 : 0;
            int lenS = (int)S.size();
            i128 m1 = 0, m2 = 0, D_new = 0, LS = 1;
            if (!D_has) {
                for (int d : S) LS = lcm128(LS, d);
                i128 D_loc = LS / step;
                D_new = lcm128(D, D_loc);
                m1 = D_new;
                m2 = D_loc;
            } else {
                LS = D;
                for (int d : S) LS = lcm128(LS, d);
                D_new = LS / step;
                m1 = D_new;
                m2 = LS;
            }
            int tie_p = rev_tie ? p : -p;
            auto cur_sc = std::make_tuple(cat, lenS, m1, m2, tie_p);
            auto best_sc = std::make_tuple(best_cat, best_len, best_m1, best_m2, rev_tie ? best_p : -best_p);
            if (!has_best || cur_sc < best_sc) {
                has_best = true;
                best_cat = cat;
                best_len = lenS;
                best_m1 = m1;
                best_m2 = m2;
                best_p = p;
                best_e = e;
                best_e2 = e2;
                best_Dnew = D_new;
                best_LS = LS;
                best_S = std::move(S);
            }
        }

        std::vector<int> next_rem;
        next_rem.reserve(rem.size());
        for (int d : rem)
            if (vp(d, best_p) < best_e) next_rem.push_back(d);
        rem.swap(next_rem);

        if (rev_tie) std::reverse(best_S.begin(), best_S.end());
        i128 step = 1;
        for (int t = 0; t < best_e - best_e2; ++t) step *= best_p;

        if (best_cat == 0) {
            i64 L_S = (i64)best_LS;
            std::vector<OracleState> loc = {{0, 0, (u128)0}};
            for (int d : best_S) {
                i64 w = L_S / d;
                u128 bit = (u128)1 << d;
                size_t sz = loc.size();
                for (size_t i = 0; i < sz; ++i) {
                    i64 nn = loc[i].num + w;
                    if (nn <= L_S) loc.push_back({nn, loc[i].len + 1, loc[i].mask | bit});
                }
                dedup_min_len(loc);
            }
            std::vector<OracleState> loc_red;
            for (auto& st : loc) {
                if (st.num % (i64)step == 0) {
                    st.num /= (i64)step;
                    loc_red.push_back(st);
                }
            }
            i128 D_loc = best_LS / step;
            i64 m1 = (i64)(best_Dnew / D);
            i64 m2 = (i64)(best_Dnew / D_loc);
            i64 D_new64 = (i64)best_Dnew;
            std::vector<OracleState> ndp;
            ndp.reserve(dp.size() * 2 + 16);
            for (const auto& a : dp) {
                i64 base = a.num * m1;
                if (base > D_new64) continue;
                for (const auto& b : loc_red) {
                    i64 v = base + b.num * m2;
                    if (v <= D_new64) ndp.push_back({v, a.len + b.len, a.mask | b.mask});
                }
            }
            dedup_min_len(ndp);
            dp.swap(ndp);
            D = best_Dnew;
        } else {
            i64 L64 = (i64)best_LS;
            i64 mD = L64 / (i64)D;
            for (auto& st : dp) st.num *= mD;
            for (int d : best_S) {
                i64 w = L64 / d;
                u128 bit = (u128)1 << d;
                size_t sz = dp.size();
                for (size_t i = 0; i < sz; ++i) {
                    i64 nn = dp[i].num + w;
                    if (nn <= L64) dp.push_back({nn, dp[i].len + 1, dp[i].mask | bit});
                }
                dedup_min_len(dp);
            }
            std::vector<OracleState> ndp;
            ndp.reserve(dp.size());
            for (auto& st : dp) {
                if (st.num % (i64)step == 0) {
                    st.num /= (i64)step;
                    ndp.push_back(st);
                }
            }
            dedup_min_len(ndp);
            dp.swap(ndp);
            D = best_Dnew;
        }
    }

    for (const auto& st : dp) {
        if (st.num == 1) {
            if (!verify_sum1_mask(st.mask, n)) throw std::runtime_error("Oracle produced invalid mask!");
            return st.mask;
        }
    }
    return 0;
}

struct ObsPool {
    std::vector<std::pair<u128, int>> items;  // (mask, popcount)

    void add(u128 sm) {
        int pc = popcount128(sm);
        for (const auto& it : items)
            if (it.first == sm) return;
        items.emplace_back(sm, pc);
        std::sort(items.begin(), items.end(), [](const auto& a, const auto& b) {
            return a.second < b.second;
        });
    }
};

struct SearchCtx {
    int n;
    int mode;  // 0 = Solver A (freq desc, reuse pool), 1 = Solver B (asc, rev oracle, fresh pool)
    ObsPool& pool;
    u128 full_mask;
    u128 witness_del = 0;
    size_t oracle_calls = 0;
    std::chrono::steady_clock::time_point deadline;
    bool timed_out = false;

    bool can_hit(u128 avail_mask, int rem_k, u128 forbid) {
        if ((oracle_calls & 31) == 0 && std::chrono::steady_clock::now() > deadline) {
            timed_out = true;
            return false;
        }

        // Gather active obstructions & check zero-candidate / unit propagation / best branch
        std::vector<u128> uncov;
        u128 best_s = 0;
        int best_cands = 1000;
        for (const auto& it : pool.items) {
            u128 sm = it.first;
            if ((sm & avail_mask) != sm) continue;
            u128 cands = sm & ~forbid;
            if (cands == 0) return false;
            int cc = popcount128(cands);
            if (cc == 1) {
                if (rem_k == 0) return false;
                int x = ctz128(cands);
                return can_hit(avail_mask ^ ((u128)1 << x), rem_k - 1, forbid);
            }
            uncov.push_back(sm);
            if (cc < best_cands) {
                best_cands = cc;
                best_s = sm;
            }
        }

        if (uncov.empty()) {
            oracle_calls++;
            u128 w = padic_min_subset_sum_1(avail_mask, n, mode == 1);
            if (w == 0) {
                witness_del = full_mask ^ avail_mask;
                return true;
            }
            pool.add(w);
            best_s = w;
            uncov.push_back(w);
            if ((best_s & ~forbid) == 0) return false;
        }

        if (rem_k == 0) return false;

        // Greedy disjoint packing lower bound (items already ordered by size ascending)
        int disj = 0;
        u128 used = 0;
        for (u128 sm : uncov) {
            if ((sm & used) == 0) {
                disj++;
                used |= sm;
                if (disj > rem_k) return false;
            }
        }

        std::vector<int> cands;
        u128 cmask = best_s & ~forbid;
        while (cmask) {
            int x = ctz128(cmask);
            cands.push_back(x);
            cmask &= cmask - 1;
        }

        if (mode == 0) {
            std::sort(cands.begin(), cands.end(), [&](int a, int b) {
                int fa = 0, fb = 0;
                for (u128 sm : uncov) {
                    if ((sm >> a) & 1) fa++;
                    if ((sm >> b) & 1) fb++;
                }
                if (fa != fb) return fa > fb;
                return a < b;
            });
        }  // mode 1 branches in ascending x order

        u128 cur_forbid = forbid;
        for (int x : cands) {
            if (can_hit(avail_mask ^ ((u128)1 << x), rem_k - 1, cur_forbid)) return true;
            if (timed_out) return false;
            cur_forbid |= ((u128)1 << x);
        }
        return false;
    }
};

static std::vector<int> mask_to_del_vec(u128 del_mask, int n) {
    std::vector<int> out = {1};
    for (int x = 2; x <= n; ++x)
        if ((del_mask >> x) & 1) out.push_back(x);
    return out;
}

int main(int argc, char** argv) {
    int N_MAX_REQ = (argc > 1) ? std::stoi(argv[1]) : 75;
    int MAX_STEP_SECS = (argc > 2) ? std::stoi(argv[2]) : 50;
    const std::vector<int> OEIS = {
        0,1,2,3,4,4,5,6,7,8,9,10,11,12,12,13,14,15,16,16,17,18,19,19,20,21,22,22,23,24,
        25,26,26,27,28,29,30,31,32,33,34,34,35,36,37,38,39,40,41,42,43,43,44,45,46,46,47,48,49
    };

    std::vector<int> ans(N_MAX_REQ + 1, 0), dels(N_MAX_REQ + 1, 1);
    std::vector<u128> wit_del(N_MAX_REQ + 1, 0);
    ObsPool shared_pool;
    int completed_n = 1;
    auto global_t0 = std::chrono::steady_clock::now();
    auto global_deadline = global_t0 + std::chrono::seconds(190);

    std::cout << "=== Solver A: Implicit Hitting-Set + p-adic Oracle for A390393 ===" << std::endl;
    int cur_del = 1;  // total deletions including 1
    u128 last_del_mask = 0;

    for (int n = 2; n <= N_MAX_REQ; ++n) {
        auto t0 = std::chrono::steady_clock::now();
        auto step_deadline = std::min(global_deadline, t0 + std::chrono::seconds(MAX_STEP_SECS));
        u128 full_mask = 0;
        for (int x = 2; x <= n; ++x) full_mask |= ((u128)1 << x);

        int k_budget = cur_del - 1;
        size_t ocalls = 0;
        bool ok = false;
        if (padic_min_subset_sum_1(full_mask & ~last_del_mask, n, false) == 0) {
            wit_del[n] = last_del_mask;
            ok = true;
            ocalls = 1;
        } else {
            SearchCtx ctx{n, 0, shared_pool, full_mask, 0, 0, step_deadline};
            ok = ctx.can_hit(full_mask, k_budget, 0);
            ocalls = ctx.oracle_calls;
            if (ctx.timed_out) {
                std::cout << "Stopped cleanly at n=" << n << " due to time budget. Completed up to n=" << completed_n << std::endl;
                break;
            }
            if (ok) {
                wit_del[n] = ctx.witness_del;
                last_del_mask = ctx.witness_del;
            }
        }

        if (!ok) {
            cur_del++;
            // Note: last_del_mask + bit(n) is valid! Still verify via solver B later.
            wit_del[n] = last_del_mask | ((u128)1 << n);
            last_del_mask = wit_del[n];
        }

        dels[n] = cur_del;
        ans[n] = n - cur_del;
        completed_n = n;
        double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();

        if (n <= (int)OEIS.size() && ans[n] != OEIS[n - 1]) {
            throw std::runtime_error("Mismatch with OEIS at n=" + std::to_string(n) +
                                     " got " + std::to_string(ans[n]) + " expected " + std::to_string(OEIS[n - 1]));
        }
        if (n >= 55 || !ok || n <= 10) {
            std::cout << "  A390393(" << n << ") = " << ans[n] << "  (del=" << cur_del
                      << (ok ? " HIT" : " UNSAT+1") << ", oracle=" << ocalls
                      << ", pool=" << shared_pool.items.size() << ", " << dt << "s)" << std::endl;
        }
    }

    // Dual Verification (Solver B):
    // 1. Independently verify every deletion witness via reversed-tie oracle.
    // 2. For every UNSAT jump (where dels[n] > dels[n-1]), independently prove UNSAT at k_budget = dels[n] - 2
    //    using Solver B (fresh pool, reversed oracle, ascending branching).
    std::cout << "=== Solver B: Independent Verification (Fresh Pool + Reversed Schedule) n=2.." << completed_n << " ===" << std::endl;
    std::vector<int> unsat_ns;
    for (int n = 2; n <= completed_n; ++n) {
        u128 full_mask = 0;
        for (int x = 2; x <= n; ++x) full_mask |= ((u128)1 << x);
        if (padic_min_subset_sum_1(full_mask & ~wit_del[n], n, true) != 0) {
            throw std::runtime_error("Witness failed Solver B reversed oracle at n=" + std::to_string(n));
        }
        if (popcount128(wit_del[n]) + 1 > dels[n]) {
            throw std::runtime_error("Witness deletion size too big at n=" + std::to_string(n));
        }
        if (dels[n] > dels[n - 1]) unsat_ns.push_back(n);
    }

    std::vector<int> unsat_ok(unsat_ns.size(), 0);
    #pragma omp parallel for schedule(dynamic)
    for (size_t i = 0; i < unsat_ns.size(); ++i) {
        int n = unsat_ns[i];
        ObsPool fresh_pool;
        u128 full_mask = 0;
        for (int x = 2; x <= n; ++x) full_mask |= ((u128)1 << x);
        auto dl = std::chrono::steady_clock::now() + std::chrono::seconds(180);
        SearchCtx ctx{n, 1, fresh_pool, full_mask, 0, 0, dl};
        bool res = ctx.can_hit(full_mask, dels[n] - 2, 0);
        if (!ctx.timed_out && !res) unsat_ok[i] = 1;
    }
    for (size_t i = 0; i < unsat_ns.size(); ++i) {
        if (unsat_ok[i] != 1) {
            throw std::runtime_error("Solver B UNSAT verification failed at n=" + std::to_string(unsat_ns[i]));
        }
    }
    std::cout << "  Solver B independently verified ALL " << completed_n << " witnesses AND ALL "
              << unsat_ns.size() << " UNSAT jumps!" << std::endl;

    std::ofstream out("/home/antigravity/erdos_straus_lab/discoveries/a390393_results.txt");
    for (int n = 1; n <= completed_n; ++n) {
        auto dv = mask_to_del_vec(wit_del[n], n);
        out << n << " " << ans[n] << " [";
        for (size_t i = 0; i < dv.size(); ++i) out << (i ? "," : "") << dv[i];
        out << "]\n";
    }
    std::cout << "Saved discoveries/a390393_results.txt (n = 1.." << completed_n << ")" << std::endl;
    return 0;
}
