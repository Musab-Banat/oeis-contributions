// Exact Dual-Method Implicit Hitting-Set Solver for OEIS A391592 (Erdos Problem #321):
//   a(n) = R(n) = max size of a subset S of {1..n} such that all subset sums of
//          {1/k : k in S} are distinct (equivalently, no nonempty signed relation
//          sum_{x in S} eps_x / x = 0 with eps_x in {-1, 0, +1}).
//
// Method 1 (Solver A):
//   - Iterative p-adic immune-element reduction (elements that cannot appear in any
//     nonempty signed sum == 0 mod p at the peak p-adic valuation of the available set).
//   - Pre-seeded short minimal relations (length 3 and length 4) in {1..n}.
//   - Lazy implicit hitting-set branch-and-bound with unit propagation, greedy disjoint
//     obstruction packing lower bound, and highest-frequency branching on the shortest
//     uncovered obstruction.
//   - Exact p-adic valuation-peeling signed-zero-sum oracle returning a short (minimum-
//     cardinality) nonempty obstruction (pos, neg), verified with GMP mpq_class exactness.
// Method 2 (Solver B):
//   - Reversed prime tie-break in the p-adic oracle, ascending-value branching order,
//     and an independent fresh obstruction pool re-verifying every witness set AND every
//     UNSAT deletion jump (a(n) == a(n-1)).

#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <gmpxx.h>
#include <iostream>
#include <omp.h>
#include <stdexcept>
#include <string>
#include <tuple>
#include <vector>

using i64 = int64_t;
using i128 = __int128_t;
using u128 = __uint128_t;

static inline int popcount128(u128 m) {
    return __builtin_popcountll(static_cast<uint64_t>(m)) +
           __builtin_popcountll(static_cast<uint64_t>(m >> 64));
}

static inline int ctz128(u128 m) {
    uint64_t lo = static_cast<uint64_t>(m);
    if (lo) return __builtin_ctzll(lo);
    return 64 + __builtin_ctzll(static_cast<uint64_t>(m >> 64));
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
    if (q > (static_cast<i128>(4000000000000000LL)) / b) {
        throw std::overflow_error("Oracle LCM overflow");
    }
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

static int mod_inv_prime(int a, int p) {
    int r = 1, e = p - 2;
    a %= p;
    while (e > 0) {
        if (e & 1) r = (r * a) % p;
        a = (a * a) % p;
        e >>= 1;
    }
    return r;
}

static void add_primes(i128 x, std::vector<int>& out) {
    for (int f = 2; static_cast<i128>(f) * f <= x; f += (f == 2 ? 1 : 2)) {
        if (x % f == 0) {
            out.push_back(f);
            while (x % f == 0) x /= f;
        }
    }
    if (x > 1) out.push_back(static_cast<int>(x));
}

// Exact rational verification via GMP (overflow-free for arbitrary n).
static bool verify_zero_sum_masks(u128 pos, u128 neg, int n) {
    if ((pos & neg) != 0) return false;
    if ((pos | neg) == 0) return false;
    mpq_class sum(0);
    for (int x = 1; x <= n; ++x) {
        if ((pos >> x) & 1) sum += mpq_class(1, x);
        if ((neg >> x) & 1) sum -= mpq_class(1, x);
    }
    return sum == 0;
}

// Removes elements from `rem` that provably cannot appear in any nonempty signed zero-sum.
static void prune_immune(std::vector<int>& rem) {
    bool changed = true;
    std::vector<int> primes;
    while (changed && !rem.empty()) {
        changed = false;
        primes.clear();
        for (int x : rem) add_primes(x, primes);
        std::sort(primes.begin(), primes.end());
        primes.erase(std::unique(primes.begin(), primes.end()), primes.end());

        for (int p : primes) {
            int e = 0;
            for (int x : rem) e = std::max(e, vp(x, p));
            int pe = 1;
            for (int i = 0; i < e; ++i) pe *= p;
            std::vector<int> cls;
            for (int x : rem)
                if (x % pe == 0) cls.push_back(x);
            if (cls.size() == 1) {
                rem.erase(std::find(rem.begin(), rem.end(), cls[0]));
                changed = true;
                break;
            }
            if (p <= 120 && cls.size() <= 14) {
                std::vector<int> invs;
                invs.reserve(cls.size());
                for (int x : cls) invs.push_back(mod_inv_prime((x / pe) % p, p));
                u128 mask_all = (p == 128) ? ~static_cast<u128>(0)
                                           : ((static_cast<u128>(1) << p) - 1);
                bool removed = false;
                for (size_t i = 0; i < cls.size(); ++i) {
                    int target = invs[i];
                    u128 reach = 1;
                    for (size_t j = 0; j < cls.size(); ++j) {
                        if (i == j) continue;
                        int v = invs[j];
                        u128 rp = ((reach << v) | (reach >> (p - v))) & mask_all;
                        u128 rm = ((reach >> v) | (reach << (p - v))) & mask_all;
                        reach |= rp | rm;
                        if ((reach >> target) & 1) break;
                    }
                    if (!((reach >> target) & 1)) {
                        rem.erase(std::find(rem.begin(), rem.end(), cls[i]));
                        changed = true;
                        removed = true;
                        break;
                    }
                }
                if (removed) break;
            }
        }
    }
}

struct SignedState {
    i64 num; // always >= 0 by sign symmetry
    int len;
    u128 pos;
    u128 neg;
};

static void dedup_signed(std::vector<SignedState>& v) {
    std::sort(v.begin(), v.end(), [](const SignedState& a, const SignedState& b) {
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

// Returns support mask (pos | neg) of a minimum-cardinality nonempty signed zero-sum
// subset of avail_mask, or 0 if all subset sums of {1/k : k in avail_mask} are distinct.
static u128 padic_min_zero_sum(u128 avail_mask, int n, bool rev_tie) {
    std::vector<int> rem;
    rem.reserve(n);
    for (int x = 1; x <= n; ++x)
        if ((avail_mask >> x) & 1) rem.push_back(x);
    prune_immune(rem);
    if (rem.size() < 3) return 0;

    int best_len = n + 1;
    u128 best_pos = 0, best_neg = 0;
    auto record_hit = [&](int len, u128 pos, u128 neg) {
        if (len > 0 && len < best_len) {
            best_len = len;
            best_pos = pos;
            best_neg = neg;
        }
    };

    i128 D = 1;
    std::vector<SignedState> dp = {{0, 0, 0, 0}};

    while (!rem.empty() || D > 1) {
        std::vector<int> primes;
        add_primes(D, primes);
        for (int d : rem) add_primes(d, primes);
        std::sort(primes.begin(), primes.end());
        primes.erase(std::unique(primes.begin(), primes.end()), primes.end());

        if (primes.empty()) {
            // D == 1 and rem is either empty or {1}.
            if (!rem.empty() && rem[0] == 1) {
                u128 bit1 = static_cast<u128>(1) << 1;
                for (const auto& st : dp) {
                    if (st.num == 1) {
                        record_hit(st.len + 1, st.pos, st.neg | bit1);
                    }
                }
            }
            break;
        }

        bool has_best = false;
        int best_cat = 0, best_slen = 0, best_p = 0, best_e = 0, best_e2 = 0;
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
            int lenS = static_cast<int>(S.size());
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
            auto best_sc = std::make_tuple(best_cat, best_slen, best_m1, best_m2,
                                           rev_tie ? best_p : -best_p);
            if (!has_best || cur_sc < best_sc) {
                has_best = true;
                best_cat = cat;
                best_slen = lenS;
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
        i64 step = 1;
        for (int t = 0; t < best_e - best_e2; ++t) step *= best_p;

        long double rem_sum = 0.0L;
        for (int d : rem) rem_sum += 1.0L / static_cast<long double>(d);
        long double s_sum = 0.0L;
        for (int d : best_S) s_sum += 1.0L / static_cast<long double>(d);
        long double dp_max = 0.0L;
        for (const auto& st : dp) {
            long double val = static_cast<long double>(st.num) / static_cast<long double>(D);
            if (val > dp_max) dp_max = val;
        }
        i64 max_after = static_cast<i64>(std::ceil((rem_sum + 1e-9L) * static_cast<long double>(best_Dnew)));

        if (best_cat == 0) {
            i64 L_S = static_cast<i64>(best_LS);
            std::vector<SignedState> loc = {{0, 0, 0, 0}};
            long double tail_s = s_sum;
            for (int d : best_S) {
                tail_s -= 1.0L / static_cast<long double>(d);
                i64 cap_loc = static_cast<i64>(std::ceil((dp_max + rem_sum + tail_s + 1e-9L) * static_cast<long double>(L_S)));
                i64 w = L_S / d;
                u128 bit = static_cast<u128>(1) << d;
                size_t sz = loc.size();
                loc.reserve(sz * 3);
                for (size_t i = 0; i < sz; ++i) {
                    auto st = loc[i];
                    int nl = st.len + 1;
                    if (nl > best_len) continue;
                    // +w
                    i64 np = st.num + w;
                    if (np <= cap_loc && nl < best_len) {
                        loc.push_back({np, nl, st.pos | bit, st.neg});
                    }
                    // -w (skip when st.num == 0 by sign symmetry!)
                    if (st.num > 0) {
                        if (st.num == w) {
                            record_hit(nl, st.pos, st.neg | bit);
                        } else if (st.num > w) {
                            i64 nm = st.num - w;
                            if (nm <= cap_loc && nl < best_len) {
                                loc.push_back({nm, nl, st.pos, st.neg | bit});
                            }
                        } else {
                            i64 nm = w - st.num;
                            if (nm <= cap_loc && nl < best_len) {
                                loc.push_back({nm, nl, st.neg | bit, st.pos});
                            }
                        }
                    }
                }
                dedup_signed(loc);
            }
            i64 D_loc = static_cast<i64>(best_LS / step);
            i64 cap_loc_red = static_cast<i64>(std::ceil((dp_max + rem_sum + 1e-9L) * static_cast<long double>(D_loc)));
            std::vector<SignedState> loc_red;
            for (auto& st : loc) {
                if (st.num % step == 0) {
                    st.num /= step;
                    if (st.num <= cap_loc_red && st.len < best_len) loc_red.push_back(st);
                }
            }
            if (loc_red.size() <= 1) {
                // Only {0, 0} survives in loc_red; wait if D_new == D nothing changes!
                if (best_Dnew != D) {
                    i64 m1 = static_cast<i64>(best_Dnew / D);
                    for (auto& st : dp) st.num *= m1;
                    D = best_Dnew;
                }
                continue;
            }
            i64 m1 = static_cast<i64>(best_Dnew / D);
            i64 m2 = static_cast<i64>(best_Dnew / D_loc);
            std::vector<SignedState> ndp;
            ndp.reserve(dp.size() * 2 + 16);
            for (const auto& a : dp) {
                i64 an = a.num * m1;
                for (const auto& b : loc_red) {
                    int nl = a.len + b.len;
                    if (nl > best_len) continue;
                    i64 bn = b.num * m2;
                    i64 vp_sum = an + bn;
                    if (vp_sum <= max_after && (vp_sum == 0 || nl < best_len)) {
                        if (vp_sum == 0 && nl > 0) record_hit(nl, a.pos | b.pos, a.neg | b.neg);
                        else ndp.push_back({vp_sum, nl, a.pos | b.pos, a.neg | b.neg});
                    }
                    if (an > 0 && bn > 0) {
                        if (an == bn) {
                            record_hit(nl, a.pos | b.neg, a.neg | b.pos);
                        } else if (an > bn) {
                            i64 vd = an - bn;
                            if (vd <= max_after && nl < best_len) {
                                ndp.push_back({vd, nl, a.pos | b.neg, a.neg | b.pos});
                            }
                        } else {
                            i64 vd = bn - an;
                            if (vd <= max_after && nl < best_len) {
                                ndp.push_back({vd, nl, a.neg | b.pos, a.pos | b.neg});
                            }
                        }
                    }
                }
            }
            dedup_signed(ndp);
            dp.swap(ndp);
            D = best_Dnew;
        } else {
            i64 L64 = static_cast<i64>(best_LS);
            i64 mD = L64 / static_cast<i64>(D);
            for (auto& st : dp) st.num *= mD;
            long double tail_s = s_sum;
            for (int d : best_S) {
                tail_s -= 1.0L / static_cast<long double>(d);
                i64 cap = static_cast<i64>(std::ceil((rem_sum + tail_s + 1e-9L) * static_cast<long double>(L64)));
                i64 w = L64 / d;
                u128 bit = static_cast<u128>(1) << d;
                size_t sz = dp.size();
                dp.reserve(sz * 3);
                for (size_t i = 0; i < sz; ++i) {
                    auto st = dp[i];
                    int nl = st.len + 1;
                    if (nl > best_len) continue;
                    i64 np = st.num + w;
                    if (np <= cap && nl < best_len) {
                        dp.push_back({np, nl, st.pos | bit, st.neg});
                    }
                    if (st.num > 0) {
                        if (st.num == w) {
                            record_hit(nl, st.pos, st.neg | bit);
                        } else if (st.num > w) {
                            i64 nm = st.num - w;
                            if (nm <= cap && nl < best_len) {
                                dp.push_back({nm, nl, st.pos, st.neg | bit});
                            }
                        } else {
                            i64 nm = w - st.num;
                            if (nm <= cap && nl < best_len) {
                                dp.push_back({nm, nl, st.neg | bit, st.pos});
                            }
                        }
                    }
                }
                dedup_signed(dp);
            }
            std::vector<SignedState> ndp;
            ndp.reserve(dp.size());
            for (auto& st : dp) {
                if (st.num % step == 0) {
                    st.num /= step;
                    if (st.num <= max_after && (st.num == 0 || st.len < best_len)) {
                        ndp.push_back(st);
                    }
                }
            }
            dedup_signed(ndp);
            dp.swap(ndp);
            D = best_Dnew;
        }
        if (best_len <= 3) break;
    }

    if (best_len <= n) {
        if (!verify_zero_sum_masks(best_pos, best_neg, n)) {
            throw std::runtime_error("Oracle produced invalid signed zero-sum!");
        }
        return best_pos | best_neg;
    }
    return 0;
}

struct ObsPool {
    std::vector<std::pair<u128, int>> items;
    std::vector<u128> added_log;

    void add(u128 sm) {
        int pc = popcount128(sm);
        for (const auto& it : items) {
            if ((it.first & sm) == it.first) return; // subsumed
        }
        items.erase(std::remove_if(items.begin(), items.end(), [&](const auto& it) {
            return (sm & it.first) == sm;
        }), items.end());
        items.emplace_back(sm, pc);
        added_log.push_back(sm);
        std::sort(items.begin(), items.end(), [](const auto& a, const auto& b) {
            if (a.second != b.second) return a.second < b.second;
            return a.first < b.first;
        });
    }
};

// Pre-seed all minimal length-3 and length-4 relations involving elements <= n.
static void preseed_small_relations(ObsPool& pool, int n) {
    auto bit = [](int x) { return static_cast<u128>(1) << x; };
    for (int a = 1; a <= n; ++a) {
        for (int b = a + 1; b <= n; ++b) {
            int num = b - a;
            int den = a * b;
            if (den % num == 0) {
                int c = den / num;
                if (c > b && c <= n) pool.add(bit(a) | bit(b) | bit(c));
            }
        }
    }
    for (int a = 1; a <= n; ++a) {
        for (int c = a + 1; c <= n; ++c) {
            for (int d = c + 1; d <= n; ++d) {
                i64 num = static_cast<i64>(a) * (c + d) - static_cast<i64>(c) * d;
                i64 den = static_cast<i64>(a) * c * d;
                if (num > 0 && den % num == 0) {
                    i64 b = den / num;
                    if (b > d && b <= n) pool.add(bit(a) | bit(b) | bit(c) | bit(d));
                }
                i64 num2 = static_cast<i64>(c) * d - static_cast<i64>(a) * (c + d);
                if (num2 > 0 && den % num2 == 0) {
                    i64 d2 = den / num2;
                    if (d2 > d && d2 <= n) pool.add(bit(a) | bit(c) | bit(d) | bit(d2));
                }
            }
        }
    }
}

struct SearchCtx {
    int n;
    int mode; // 0 = Solver A, 1 = Solver B (reversed oracle, ascending branch)
    ObsPool& pool;
    u128 full_mask;
    u128 witness_del = 0;
    size_t nodes = 0;
    size_t oracle_calls = 0;
    std::chrono::steady_clock::time_point deadline;
    bool timed_out = false;

    bool can_hit_rec(u128 avail_mask, int rem_k, u128 forbid,
                     const std::vector<u128>& parent_clauses, size_t seen_log) {
        if ((++nodes & 1023) == 0 && std::chrono::steady_clock::now() > deadline) {
            timed_out = true;
            return false;
        }

        std::vector<u128> uncov;
        uncov.reserve(parent_clauses.size() + (pool.added_log.size() - seen_log));
        auto ingest = [&](u128 sm) -> int {
            if ((sm & avail_mask) != sm) return 0;
            u128 cands = sm & ~forbid;
            if (cands == 0) return -1;
            if ((cands & (cands - 1)) == 0) {
                if (rem_k == 0) return -1;
                avail_mask ^= cands;
                --rem_k;
                return 1;
            }
            uncov.push_back(sm);
            return 0;
        };

        bool dirty = false;
        for (u128 sm : parent_clauses) {
            int r = ingest(sm);
            if (r < 0) return false;
            if (r > 0) dirty = true;
        }
        size_t cur_log = pool.added_log.size();
        for (size_t i = seen_log; i < cur_log; ++i) {
            int r = ingest(pool.added_log[i]);
            if (r < 0) return false;
            if (r > 0) dirty = true;
        }
        seen_log = cur_log;

        // Finish fixed-point unit propagation solely over shrinking `uncov`.
        while (dirty) {
            dirty = false;
            size_t w = 0;
            for (size_t i = 0; i < uncov.size(); ++i) {
                u128 sm = uncov[i];
                if ((sm & avail_mask) != sm) continue;
                u128 cands = sm & ~forbid;
                if (cands == 0) return false;
                if ((cands & (cands - 1)) == 0) {
                    if (rem_k == 0) return false;
                    avail_mask ^= cands;
                    --rem_k;
                    dirty = true;
                    continue;
                }
                uncov[w++] = sm;
            }
            uncov.resize(w);
        }

        while (uncov.empty()) {
            ++oracle_calls;
            u128 w = padic_min_zero_sum(avail_mask, n, mode == 1);
            if (w == 0) {
                witness_del = full_mask ^ avail_mask;
                return true;
            }
            pool.add(w);
            seen_log = pool.added_log.size();
            u128 cands = w & ~forbid;
            if (cands == 0 || rem_k == 0) return false;
            if ((cands & (cands - 1)) == 0) {
                avail_mask ^= cands;
                --rem_k;
                continue;
            }
            uncov.push_back(w);
        }

        if (rem_k == 0) return false;

        // Residual candidate-disjoint packing (2-clauses first, then 3-clauses, then wider).
        u128 used = 0;
        int disj = 0;
        u128 not_forbid = ~forbid;
        int freq[128] = {0};
        int best_cc = 1000;
        u128 best_s = 0;

        for (u128 sm : uncov) {
            u128 c = sm & not_forbid;
            int cc = popcount128(c);
            if (cc == 2 && (c & used) == 0) {
                if (++disj > rem_k) return false;
                used |= c;
            }
            if (cc < best_cc) {
                best_cc = cc;
                best_s = sm;
            }
            if (mode == 0) {
                u128 t = c;
                while (t) {
                    freq[ctz128(t)]++;
                    t &= t - 1;
                }
            }
        }
        if (disj + static_cast<int>(uncov.size()) > rem_k) {
            for (u128 sm : uncov) {
                u128 c = sm & not_forbid;
                if ((c & used) == 0 && popcount128(c) == 3) {
                    if (++disj > rem_k) return false;
                    used |= c;
                }
            }
            for (u128 sm : uncov) {
                u128 c = sm & not_forbid;
                if ((c & used) == 0) {
                    if (++disj > rem_k) return false;
                    used |= c;
                }
            }
        }

        if (mode == 0) {
            int max_f = 1;
            u128 rem_u = avail_mask & not_forbid;
            while (rem_u) {
                int x = ctz128(rem_u);
                if (freq[x] > max_f) max_f = freq[x];
                rem_u &= rem_u - 1;
            }
            if (static_cast<int>(uncov.size()) > rem_k * max_f) return false;

            int best_score = -1;
            for (u128 sm : uncov) {
                u128 c = sm & not_forbid;
                if (popcount128(c) != best_cc) continue;
                int sc = 0;
                while (c) {
                    sc += freq[ctz128(c)];
                    c &= c - 1;
                }
                if (sc > best_score) {
                    best_score = sc;
                    best_s = sm;
                }
            }
        }

        int cands[128];
        int ncand = 0;
        u128 cmask = best_s & not_forbid;
        while (cmask) {
            cands[ncand++] = ctz128(cmask);
            cmask &= cmask - 1;
        }
        if (mode == 0) {
            std::sort(cands, cands + ncand, [&](int a, int b) {
                if (freq[a] != freq[b]) return freq[a] > freq[b];
                return a < b;
            });
        }

        u128 cur_forbid = forbid;
        for (int i = 0; i < ncand; ++i) {
            int x = cands[i];
            if (can_hit_rec(avail_mask ^ (static_cast<u128>(1) << x), rem_k - 1, cur_forbid, uncov, seen_log)) {
                return true;
            }
            if (timed_out) return false;
            cur_forbid |= (static_cast<u128>(1) << x);
        }
        return false;
    }

    bool can_hit(u128 avail_mask, int rem_k, u128 forbid) {
        std::vector<u128> init;
        init.reserve(pool.items.size());
        for (const auto& it : pool.items) init.push_back(it.first);
        return can_hit_rec(avail_mask, rem_k, forbid, init, pool.added_log.size());
    }
};

int main(int argc, char** argv) {
    int N_MAX = (argc >= 2) ? std::stoi(argv[1]) : 66;
    int STEP_SECS = (argc >= 3) ? std::stoi(argv[2]) : 25;
    int TOTAL_SECS = (argc >= 4) ? std::stoi(argv[3]) : 90;

    const std::vector<int> OEIS = {
        1,2,3,4,5,5,6,7,8,9,10,10,11,12,12,13,14,14,15,15,15,16,17,17,18,19,20,20,21,21,
        22,23,23,24,24,25,26,27,28,28,29,29,30,31,31,32,33,33,34,35,36,36,37,37
    };

    ObsPool shared_pool;
    std::vector<int> ans(N_MAX + 1, 0), dels(N_MAX + 1, 0);
    std::vector<u128> wit_del(N_MAX + 1, 0);
    int cur_del = 0;
    u128 last_del = 0;
    int completed = 0;
    auto g0 = std::chrono::steady_clock::now();
    auto g_dead = g0 + std::chrono::seconds(TOTAL_SECS);

    for (int n = 1; n <= N_MAX; ++n) {
        auto t0 = std::chrono::steady_clock::now();
        auto s_dead = std::min(g_dead, t0 + std::chrono::seconds(STEP_SECS));
        u128 full_mask = 0;
        for (int x = 1; x <= n; ++x) full_mask |= (static_cast<u128>(1) << x);

        preseed_small_relations(shared_pool, n);

        // Identify immune elements and forbid deleting them!
        std::vector<int> act;
        for (int x = 1; x <= n; ++x) act.push_back(x);
        prune_immune(act);
        u128 act_mask = 0;
        for (int x : act) act_mask |= (static_cast<u128>(1) << x);
        u128 immune_mask = full_mask ^ act_mask;

        bool ok = false;
        size_t ocalls = 0, nodes = 0;
        if (padic_min_zero_sum(full_mask & ~last_del, n, false) == 0) {
            ok = true;
            wit_del[n] = last_del;
            ocalls = 1;
        } else {
            SearchCtx ctx{n, 0, shared_pool, full_mask, 0, 0, 0, s_dead, false};
            ok = ctx.can_hit(full_mask, cur_del, immune_mask);
            ocalls = ctx.oracle_calls;
            nodes = ctx.nodes;
            if (ctx.timed_out) {
                std::cout << "Timeout at n=" << n << " (nodes=" << nodes
                          << ", oracle=" << ocalls << ", pool=" << shared_pool.items.size()
                          << "). Completed n=1.." << completed << ".\n";
                break;
            }
            if (ok) {
                wit_del[n] = ctx.witness_del;
                last_del = ctx.witness_del;
            }
        }
        if (!ok) {
            ++cur_del;
            wit_del[n] = last_del | (static_cast<u128>(1) << n);
            last_del = wit_del[n];
        }
        dels[n] = cur_del;
        ans[n] = n - cur_del;
        completed = n;
        if (n <= static_cast<int>(OEIS.size()) && ans[n] != OEIS[n - 1]) {
            throw std::runtime_error("OEIS mismatch at n=" + std::to_string(n) +
                                     " got=" + std::to_string(ans[n]) +
                                     " exp=" + std::to_string(OEIS[n - 1]));
        }
        double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        if (n <= 10 || n == 21 || n == 36 || n >= 50 || dt >= 0.2) {
            std::cout << "A391592(" << n << ") = " << ans[n]
                      << " (del=" << cur_del << ", act=" << act.size()
                      << (ok ? " HIT" : " UNSAT+1")
                      << ", nodes=" << nodes << ", oracle=" << ocalls
                      << ", pool=" << shared_pool.items.size()
                      << ", dt=" << dt << "s)\n" << std::flush;
        }
    }

    if (completed <= 54) {
        std::cout << "Did not surpass n=54 within budget (reached " << completed << ").\n";
        return 0;
    }

    std::cout << "=== Solver B Independent Verification n=1.." << completed << " ===\n" << std::flush;
    std::vector<int> unsat_ns;
    for (int n = 1; n <= completed; ++n) {
        u128 full_mask = 0;
        for (int x = 1; x <= n; ++x) full_mask |= (static_cast<u128>(1) << x);
        if (popcount128(wit_del[n]) > dels[n]) {
            throw std::runtime_error("Witness deletion too large at n=" + std::to_string(n));
        }
        if (padic_min_zero_sum(full_mask & ~wit_del[n], n, true) != 0) {
            throw std::runtime_error("Witness failed Solver B reversed oracle at n=" + std::to_string(n));
        }
        if (n > 1 && dels[n] > dels[n - 1]) unsat_ns.push_back(n);
    }

    std::vector<int> uok(unsat_ns.size(), 0);
    omp_set_num_threads(2);
    #pragma omp parallel for schedule(dynamic)
    for (size_t i = 0; i < unsat_ns.size(); ++i) {
        int n = unsat_ns[i];
        ObsPool fresh;
        preseed_small_relations(fresh, n);
        u128 full_mask = 0;
        for (int x = 1; x <= n; ++x) full_mask |= (static_cast<u128>(1) << x);
        auto dl = std::chrono::steady_clock::now() + std::chrono::seconds(90);
        SearchCtx ctx{n, 1, fresh, full_mask, 0, 0, 0, dl, false};
        bool res = ctx.can_hit(full_mask, dels[n] - 1, 0);
        if (!ctx.timed_out && !res) uok[i] = 1;
    }
    int verified_max = completed;
    for (size_t i = 0; i < unsat_ns.size(); ++i) {
        if (uok[i] != 1) {
            std::cout << "Solver B UNSAT jump unverified at n=" << unsat_ns[i] << "\n";
            verified_max = std::min(verified_max, unsat_ns[i] - 1);
        }
    }
    std::cout << "Solver B fully verified n=1.." << verified_max << "!\n" << std::flush;

    std::ofstream fout("discoveries/a391592_results.txt");
    for (int n = 1; n <= verified_max; ++n) {
        fout << n << " " << ans[n] << " [";
        bool first = true;
        for (int x = 1; x <= n; ++x) {
            if ((wit_del[n] >> x) & 1) {
                if (!first) fout << ",";
                fout << x;
                first = false;
            }
        }
        fout << "]\n";
    }
    return 0;
}
