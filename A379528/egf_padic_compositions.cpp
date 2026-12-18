// Dual-verified EGF p-adic valuation-peeling DP for counting compositions
// (ordered partitions) of 1 into {1/1^k, 1/2^k, ..., 1/n^k}.
// Targets:
//   - A038034 (k = 1): compositions of 1 into {1/1, 1/2, ..., 1/n}
//   - A379528 (k = 2): compositions of 1 into {1/1^2, 1/2^2, ..., 1/n^2}
//
// Mathematical identity:
//   Split D_n = {1^k, ..., n^k} into:
//     - isolated elements d with gcd(d, lcm(D_n \ {d})) = 1 (each contributes +1),
//     - active elements A_n (iteratively pruned).
//   Then with S_max = max(A_n):
//     a(n) = |isolated| + sum_{s=1}^{S_max} s! * [y^1 z^s] prod_{d in A_n} exp(z * y^{1/d}).
//   Rigorous upper bound via renewal saddle-point root t* satisfying
//   sum_{d in A_n} exp(-t* / d) <= 1:
//     a(n) <= |isolated| + S_max * exp(t*).
//   Computed modulo deterministic 60-bit CRT primes (+ 2 redundant check primes),
//   reconstructed with GMP mpz_class, and dual-verified with an independent
//   elimination order (tie_mode = 1).

#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <gmpxx.h>
#include <iostream>
#include <limits>
#include <numeric>
#include <omp.h>
#include <stdexcept>
#include <string>
#include <tuple>
#include <vector>

using u64 = uint64_t;
using u128 = unsigned __int128;

static u64 mul_mod(u64 a, u64 b, u64 m) {
    return static_cast<u64>((static_cast<u128>(a) * b) % m);
}

static u64 pow_mod(u64 a, u64 e, u64 m) {
    u64 r = 1 % m;
    a %= m;
    while (e > 0) {
        if (e & 1) r = mul_mod(r, a, m);
        a = mul_mod(a, a, m);
        e >>= 1;
    }
    return r;
}

static bool is_prime_u64(u64 n) {
    if (n < 2) return false;
    static constexpr u64 small[] = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37};
    for (u64 p : small) {
        if (n == p) return true;
        if (n % p == 0) return false;
    }
    u64 d = n - 1;
    int s = 0;
    while ((d & 1) == 0) {
        d >>= 1;
        ++s;
    }
    static constexpr u64 bases[] = {2, 325, 9375, 28178, 450775, 9780504, 1795265022};
    for (u64 a : bases) {
        if (a % n == 0) continue;
        u64 x = pow_mod(a, d, n);
        if (x == 1 || x == n - 1) continue;
        bool composite = true;
        for (int r = 1; r < s; ++r) {
            x = mul_mod(x, x, n);
            if (x == n - 1) {
                composite = false;
                break;
            }
        }
        if (composite) return false;
    }
    return true;
}

static u64 gcd_u64(u64 a, u64 b) {
    while (b) {
        u64 t = a % b;
        a = b;
        b = t;
    }
    return a;
}

static u64 lcm_u64(u64 a, u64 b) {
    return a / gcd_u64(a, b) * b;
}

static u64 inv_general_u64(u64 a, u64 m) {
    if (m == 1) return 0;
    int64_t t = 0, newt = 1;
    int64_t r = static_cast<int64_t>(m), newr = static_cast<int64_t>(a % m);
    while (newr != 0) {
        int64_t q = r / newr;
        int64_t tmp_t = t - q * newt;
        t = newt;
        newt = tmp_t;
        int64_t tmp_r = r - q * newr;
        r = newr;
        newr = tmp_r;
    }
    if (r != 1) throw std::runtime_error("inv_general_u64: not coprime");
    if (t < 0) t += static_cast<int64_t>(m);
    return static_cast<u64>(t);
}

static std::vector<u64> generate_primes_below(u64 start, int count) {
    std::vector<u64> primes;
    primes.reserve(count);
    u64 cand = (start % 2 == 0) ? start - 1 : start;
    while (static_cast<int>(primes.size()) < count) {
        if (is_prime_u64(cand)) primes.push_back(cand);
        cand -= 2;
    }
    return primes;
}

struct StepPlan {
    u64 d;
    u64 curD;
    u64 nextD;
    u64 drop; // > 1 on the last element of a peeled prime-power group
};

struct EliminationPlan {
    std::vector<u64> active;
    u64 isolated = 0;
    int s_max = 0;
    u64 peak_D = 1;
    std::vector<StepPlan> steps;
};

static int vp(u64 x, u64 p) {
    int e = 0;
    while (x % p == 0) {
        x /= p;
        ++e;
    }
    return e;
}

static std::vector<u64> prime_factors_of_set(const std::vector<u64>& S) {
    std::vector<u64> ps;
    for (u64 x : S) {
        u64 t = x;
        for (u64 p = 2; p * p <= t; ++p) {
            if (t % p == 0) {
                ps.push_back(p);
                while (t % p == 0) t /= p;
            }
        }
        if (t > 1) ps.push_back(t);
    }
    std::sort(ps.begin(), ps.end());
    ps.erase(std::unique(ps.begin(), ps.end()), ps.end());
    return ps;
}

static EliminationPlan build_plan(const std::vector<u64>& denoms, int tie_mode) {
    EliminationPlan plan;
    std::vector<u64> S;
    for (u64 d : denoms) {
        if (d == 1) {
            plan.isolated += 1;
        } else {
            S.push_back(d);
        }
    }
    std::sort(S.begin(), S.end());
    S.erase(std::unique(S.begin(), S.end()), S.end());

    // Iteratively remove isolated elements coprime to all other remaining elements.
    bool changed = true;
    while (changed) {
        changed = false;
        std::vector<u64> keep;
        for (size_t i = 0; i < S.size(); ++i) {
            bool iso = true;
            for (size_t j = 0; j < S.size(); ++j) {
                if (i != j && gcd_u64(S[i], S[j]) > 1) {
                    iso = false;
                    break;
                }
            }
            if (iso) {
                plan.isolated += 1;
                changed = true;
            } else {
                keep.push_back(S[i]);
            }
        }
        S.swap(keep);
    }

    plan.active = S;
    if (S.empty()) return plan;
    plan.s_max = static_cast<int>(*std::max_element(S.begin(), S.end()));

    u64 D = 1;
    std::vector<u64> rem = S;
    while (!rem.empty()) {
        auto primes = prime_factors_of_set(rem);
        bool has_best = false;
        std::tuple<u64, u64, size_t, int64_t> best_key;
        u64 best_drop = 1;
        std::vector<u64> best_grp;

        for (u64 p : primes) {
            int emax = 0;
            for (u64 x : rem) emax = std::max(emax, vp(x, p));
            u64 pe = 1;
            for (int i = 0; i < emax; ++i) pe *= p;

            std::vector<u64> grp;
            int rmax = 0;
            u64 newD = D;
            for (u64 x : rem) {
                if (x % pe == 0) {
                    grp.push_back(x);
                    newD = lcm_u64(newD, x);
                } else {
                    rmax = std::max(rmax, vp(x, p));
                }
            }
            u64 drop = 1;
            for (int i = 0; i < emax - rmax; ++i) drop *= p;
            u64 afterD = newD / drop;

            std::tuple<u64, u64, size_t, int64_t> key;
            if (tie_mode == 0) {
                key = {afterD, newD, grp.size(), -static_cast<int64_t>(p)};
            } else {
                key = {newD, afterD, grp.size(), static_cast<int64_t>(p)};
            }
            if (!has_best || key < best_key) {
                has_best = true;
                best_key = key;
                best_drop = drop;
                best_grp = std::move(grp);
            }
        }

        // Order elements inside best_grp.
        std::vector<u64> ordered;
        std::vector<u64> pool = best_grp;
        u64 simD = D;
        while (!pool.empty()) {
            size_t pick = 0;
            for (size_t i = 1; i < pool.size(); ++i) {
                u64 li = lcm_u64(simD, pool[i]);
                u64 lp = lcm_u64(simD, pool[pick]);
                if (tie_mode == 0) {
                    if (li < lp || (li == lp && pool[i] < pool[pick])) pick = i;
                } else {
                    if (li < lp || (li == lp && pool[i] > pool[pick])) pick = i;
                }
            }
            simD = lcm_u64(simD, pool[pick]);
            ordered.push_back(pool[pick]);
            pool.erase(pool.begin() + static_cast<ptrdiff_t>(pick));
        }

        if (tie_mode == 1 && ordered.size() >= 2 && ordered.size() <= 8) {
            // Further perturb element addition order while keeping peak_D controlled.
            u64 alt_peak = D;
            u64 tmpD = D;
            for (auto it = ordered.rbegin(); it != ordered.rend(); ++it) {
                tmpD = lcm_u64(tmpD, *it);
                alt_peak = std::max(alt_peak, tmpD);
            }
            if (alt_peak <= simD) {
                std::reverse(ordered.begin(), ordered.end());
            }
        }

        for (size_t i = 0; i < ordered.size(); ++i) {
            u64 d = ordered[i];
            u64 nextD = lcm_u64(D, d);
            u64 drop = (i + 1 == ordered.size()) ? best_drop : 1;
            u64 outD = nextD / drop;
            plan.peak_D = std::max(plan.peak_D, outD);
            plan.steps.push_back({d, D, nextD, drop});
            D = outD;
        }

        std::vector<u64> next_rem;
        for (u64 x : rem) {
            if (std::find(best_grp.begin(), best_grp.end(), x) == best_grp.end()) {
                next_rem.push_back(x);
            }
        }
        rem.swap(next_rem);
    }

    if (D != 1) throw std::runtime_error("build_plan: final D != 1");
    return plan;
}

static int rigorous_bits_bound(const EliminationPlan& plan) {
    if (plan.active.empty()) return 16;
    long double lo = 0.0L;
    long double hi = 1.0L;
    auto eval_sum = [&](long double t) {
        long double s = 0.0L;
        for (u64 d : plan.active) {
            s += std::exp(-t / static_cast<long double>(d));
        }
        return s;
    };
    while (eval_sum(hi) > 0.999999999L) hi *= 2.0L;
    for (int it = 0; it < 120; ++it) {
        long double mid = 0.5L * (lo + hi);
        if (eval_sum(mid) > 0.999999999L) {
            lo = mid;
        } else {
            hi = mid;
        }
    }
    long double log2_bound = (hi + std::log(static_cast<long double>(plan.s_max) +
                                            static_cast<long double>(plan.isolated) + 4.0L)) /
                             std::log(2.0L);
    return static_cast<int>(std::ceil(log2_bound)) + 32;
}

struct Poly {
    int lo = 0;
    std::vector<u64> c; // empty represents 0
};

static u64 eval_mod(const EliminationPlan& plan, u64 P) {
    if (plan.active.empty()) return plan.isolated % P;
    const int S = plan.s_max;
    if (P <= static_cast<u64>(S)) throw std::runtime_error("prime too small");

    std::vector<u64> fact(S + 1), inv_fact(S + 1);
    fact[0] = 1;
    for (int i = 1; i <= S; ++i) fact[i] = mul_mod(fact[i - 1], static_cast<u64>(i), P);
    inv_fact[S] = pow_mod(fact[S], P - 2, P);
    for (int i = S; i >= 1; --i) inv_fact[i - 1] = mul_mod(inv_fact[i], static_cast<u64>(i), P);

    std::vector<u128> ans_acc(S + 1, 0);
    std::vector<uint16_t> ans_cnt(S + 1, 0);

    std::vector<Poly> dp(1);
    dp[0] = {0, {1}};

    constexpr uint16_t FLUSH_LIMIT = 240; // P < 2^60 => 240 * P^2 < 2^128

    std::vector<int> dst_lo, dst_hi;
    std::vector<uint16_t> dst_cnt;
    std::vector<std::vector<u128>> dst_acc;

    for (const auto& st : plan.steps) {
        const u64 curD = st.curD;
        const u64 nextD = st.nextD;
        const u64 drop = st.drop;
        const u64 outD = nextD / drop;
        const u64 scale = nextD / curD;
        const u64 step = nextD / st.d;
        const u64 c_step = drop;
        const u64 inv_step = (drop > 1) ? inv_general_u64(step % drop, drop) : 0;

        dst_lo.assign(outD, S + 1);
        dst_hi.assign(outD, -1);
        dst_cnt.assign(outD, 0);
        if (dst_acc.size() < outD) dst_acc.resize(outD);

        for (u64 num = 0; num < curD; ++num) {
            const Poly& poly = dp[num];
            if (poly.c.empty()) continue;
            const int plo = poly.lo;
            const int plen = static_cast<int>(poly.c.size());
            const u64* src = poly.c.data();
            const u64 base = num * scale;

            u64 c0 = 0;
            if (drop > 1) {
                u64 rem = base % drop;
                u64 need = (rem == 0) ? 0 : (drop - rem);
                c0 = (static_cast<u128>(need) * inv_step) % drop;
            }

            const u64 max_c = (nextD - base) / step;
            for (u64 c = c0; c <= max_c; c += c_step) {
                const u64 pos = base + c * step;
                const u64 mul = inv_fact[c];
                const int shift = plo + static_cast<int>(c);
                const int end_deg = shift + plen - 1;
                if (pos == nextD) {
                    for (int i = 0; i < plen; ++i) {
                        int idx = shift + i;
                        ans_acc[idx] += static_cast<u128>(src[i]) * mul;
                        if (++ans_cnt[idx] == FLUSH_LIMIT) {
                            ans_acc[idx] %= P;
                            ans_cnt[idx] = 0;
                        }
                    }
                    continue;
                }
                const size_t q = static_cast<size_t>(pos / drop);
                auto& acc = dst_acc[q];
                if (dst_hi[q] < 0) {
                    if (static_cast<int>(acc.size()) <= end_deg) acc.resize(end_deg + 1, 0);
                    for (int i = 0; i < plen; ++i) {
                        acc[shift + i] = static_cast<u128>(src[i]) * mul;
                    }
                    dst_lo[q] = shift;
                    dst_hi[q] = end_deg;
                    dst_cnt[q] = 1;
                } else {
                    if (static_cast<int>(acc.size()) <= end_deg) acc.resize(end_deg + 1, 0);
                    if (shift < dst_lo[q]) {
                        std::fill(acc.begin() + shift, acc.begin() + dst_lo[q], 0);
                        dst_lo[q] = shift;
                    }
                    if (end_deg > dst_hi[q]) {
                        std::fill(acc.begin() + dst_hi[q] + 1, acc.begin() + end_deg + 1, 0);
                        dst_hi[q] = end_deg;
                    }
                    u128* dst = acc.data() + shift;
                    for (int i = 0; i < plen; ++i) {
                        dst[i] += static_cast<u128>(src[i]) * mul;
                    }
                    if (++dst_cnt[q] == FLUSH_LIMIT) {
                        for (int k = dst_lo[q]; k <= dst_hi[q]; ++k) acc[k] %= P;
                        dst_cnt[q] = 0;
                    }
                }
            }
        }

        std::vector<Poly> ndp(outD);
        for (size_t q = 0; q < outD; ++q) {
            if (dst_hi[q] < 0) continue;
            int lo = dst_lo[q];
            int hi = dst_hi[q];
            const auto& acc = dst_acc[q];
            while (lo <= hi && (acc[lo] % P) == 0) ++lo;
            while (hi >= lo && (acc[hi] % P) == 0) --hi;
            if (lo <= hi) {
                ndp[q].lo = lo;
                ndp[q].c.resize(hi - lo + 1);
                for (int k = lo; k <= hi; ++k) {
                    ndp[q].c[k - lo] = static_cast<u64>(acc[k] % P);
                }
            }
        }
        dp.swap(ndp);
    }

    u128 total = plan.isolated % P;
    for (int s = 1; s <= S; ++s) {
        u64 coeff = static_cast<u64>(ans_acc[s] % P);
        if (coeff != 0) {
            total += static_cast<u128>(coeff) * fact[s];
            total %= P;
        }
    }
    return static_cast<u64>(total % P);
}

static mpz_class mpz_from_u64(u64 x) {
    mpz_class z;
    mpz_import(z.get_mpz_t(), 1, 1, sizeof(u64), 0, 0, &x);
    return z;
}

static u64 mpz_mod_u64(const mpz_class& z, u64 m) {
    mpz_class r;
    mpz_class mm = mpz_from_u64(m);
    mpz_mod(r.get_mpz_t(), z.get_mpz_t(), mm.get_mpz_t());
    u64 out = 0;
    if (r != 0) mpz_export(&out, nullptr, 1, sizeof(u64), 0, 0, r.get_mpz_t());
    return out;
}

static mpz_class crt_reconstruct_and_check(const std::vector<u64>& primes,
                                           const std::vector<u64>& rems,
                                           int k_base) {
    mpz_class val = mpz_from_u64(rems[0]);
    mpz_class mod = mpz_from_u64(primes[0]);
    for (int i = 1; i < k_base; ++i) {
        u64 p = primes[i];
        u64 cur_mod_p = mpz_mod_u64(val, p);
        u64 M_mod_p = mpz_mod_u64(mod, p);
        u64 diff = (rems[i] >= cur_mod_p) ? (rems[i] - cur_mod_p) : (rems[i] + p - cur_mod_p);
        u64 t = mul_mod(diff, pow_mod(M_mod_p, p - 2, p), p);
        val += mod * mpz_from_u64(t);
        mod *= mpz_from_u64(p);
    }
    for (size_t i = static_cast<size_t>(k_base); i < primes.size(); ++i) {
        if (mpz_mod_u64(val, primes[i]) != rems[i]) {
            throw std::runtime_error("CRT redundant check prime MISMATCH!");
        }
    }
    return val;
}

int main(int argc, char** argv) {
    if (argc < 4) {
        std::cerr << "Usage: " << argv[0] << " <power_k> <max_n> <out_file> [verify_b_primes=0_means_full] [threads=2]\n";
        return 1;
    }
    int power_k = std::stoi(argv[1]);
    int max_n = std::stoi(argv[2]);
    std::string out_file = argv[3];
    int verify_b_primes = (argc >= 5) ? std::stoi(argv[4]) : 0; // 0 = full CRT on Solver B
    int threads = (argc >= 6) ? std::stoi(argv[5]) : 2;
    omp_set_num_threads(threads);

    auto primes_pool = generate_primes_below((1ULL << 60) - 1, 128);
    // Separate disjoint pool of check primes for Solver B when partial check is requested
    auto primes_b_pool = generate_primes_below((1ULL << 59) - 1, 128);

    std::ofstream fout(out_file);
    if (!fout) {
        std::cerr << "Failed to open output file: " << out_file << "\n";
        return 1;
    }

    auto t_start = std::chrono::steady_clock::now();
    mpz_class prev_val = 0;

    std::vector<u64> last_active;
    u64 last_isolated = 0;
    for (int n = 1; n <= max_n; ++n) {
        auto tn0 = std::chrono::steady_clock::now();
        std::vector<u64> denoms;
        denoms.reserve(n);
        for (int i = 1; i <= n; ++i) {
            u64 d = 1;
            for (int j = 0; j < power_k; ++j) d *= static_cast<u64>(i);
            denoms.push_back(d);
        }

        EliminationPlan planA = build_plan(denoms, 0);
        mpz_class val;
        int k_base = 0;
        int k_tot = 0;
        int kb = 0;
        bool reused_prime_jump = false;

        if (n > 1 && planA.active == last_active) {
            val = prev_val + mpz_from_u64(planA.isolated - last_isolated);
            last_isolated = planA.isolated;
            reused_prime_jump = true;
            if (is_prime_u64(static_cast<u64>(n)) && val != prev_val + 1) {
                throw std::runtime_error("Prime jump identity failed!");
            }
        } else {
            int bits = rigorous_bits_bound(planA);
            k_base = (bits + 58) / 59;
            k_tot = k_base + 2;
            if (k_tot > static_cast<int>(primes_pool.size())) {
                primes_pool = generate_primes_below((1ULL << 60) - 1, k_tot + 8);
            }
            std::vector<u64> ps(primes_pool.begin(), primes_pool.begin() + k_tot);
            std::vector<u64> rems(k_tot, 0);

            #pragma omp parallel for schedule(dynamic)
            for (int i = 0; i < k_tot; ++i) {
                rems[i] = eval_mod(planA, ps[i]);
            }
            val = crt_reconstruct_and_check(ps, rems, k_base);

            // Solver B: independent elimination order on disjoint prime set!
            EliminationPlan planB = build_plan(denoms, 1);
            kb = (verify_b_primes <= 0) ? k_base : verify_b_primes;
            if (kb > static_cast<int>(primes_b_pool.size())) {
                primes_b_pool = generate_primes_below((1ULL << 59) - 1, kb + 8);
            }
            std::vector<u64> psB(primes_b_pool.begin(), primes_b_pool.begin() + kb);
            std::vector<u64> remsB(kb, 0);
            #pragma omp parallel for schedule(dynamic)
            for (int i = 0; i < kb; ++i) {
                remsB[i] = eval_mod(planB, psB[i]);
            }
            if (verify_b_primes <= 0) {
                mpz_class valB = crt_reconstruct_and_check(psB, remsB, kb);
                if (valB != val) {
                    throw std::runtime_error("Solver B FULL CRT mismatch at n=" + std::to_string(n));
                }
            } else {
                for (int i = 0; i < kb; ++i) {
                    if (mpz_mod_u64(val, psB[i]) != remsB[i]) {
                        throw std::runtime_error("Solver B prime mismatch at n=" + std::to_string(n));
                    }
                }
            }

            if (is_prime_u64(static_cast<u64>(n)) && val != prev_val + 1) {
                throw std::runtime_error("Prime jump identity failed at n=" + std::to_string(n));
            }
            last_active = planA.active;
            last_isolated = planA.isolated;
        }

        prev_val = val;
        std::string s_val = val.get_str(10);
        fout << n << " " << s_val << "\n";
        fout.flush();

        double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - tn0).count();
        double tot = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_start).count();
        std::cout << "n=" << n
                  << " digits=" << s_val.size()
                  << " peakD=" << planA.peak_D
                  << " pA=" << k_tot
                  << " pB=" << kb
                  << (reused_prime_jump ? " [iso+1]" : "")
                  << " dt=" << dt << "s total=" << tot << "s\n"
                  << std::flush;
    }

    return 0;
}
