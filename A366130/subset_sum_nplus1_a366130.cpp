// Exact Dual-Verified Half-Target Bitmask Sumset DP for OEIS A366130:
//   a(n) = number of subsets of {1..n} that contain a subset summing to n + 1.
// Equivalently a(n) = 2^n - c(n), where c(n) counts subsets of {1..n} avoiding
// subset sum T = n + 1 (also giving A365377(n+1) = c(n)).
//
// Half-target theorem:
//   Let T = n + 1 and m = floor(n / 2). Split {1..n} into L = {1..m} and R = {m+1..n}.
//   The two smallest distinct elements of R sum to (m+1) + (m+2) = 2m + 3 >= n + 2 > T.
//   Hence any subset of A summing to T uses at most one element of R.
//   Therefore A = B u C (B subset L, C subset R) avoids T iff:
//     (1) T not in sumset(B), and
//     (2) for every y in C, T - y not in sumset(B).
//   After inserting all elements <= x (in ascending prefix order), any partial sum
//   s > T - (x + 1) = n - x cannot combine with any remaining element >= x + 1
//   to reach T and can be discarded cleanly.
//
// Dual verification:
//   - Brute-force 2^n enumeration for n = 0..18.
//   - Solver A: ascending order 1..m with m = floor(n/2) and tail-3 unrolling (n <= 95).
//   - Solver B: swapped-pair order with split m_B = min(n, m + 1) and full dead-bit guard
//     checked against Solver A for every single n exported!

#include <algorithm>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <omp.h>
#include <stdexcept>
#include <string>
#include <vector>

using u64 = uint64_t;
using u128 = unsigned __int128;

static std::string u128_to_str(u128 v) {
    if (v == 0) return "0";
    std::string s;
    while (v > 0) {
        s.push_back(static_cast<char>('0' + (v % 10)));
        v /= 10;
    }
    std::reverse(s.begin(), s.end());
    return s;
}

static inline int popcount128(u128 x) {
    return __builtin_popcountll(static_cast<u64>(x)) +
           __builtin_popcountll(static_cast<u64>(x >> 64));
}

struct State128 {
    u128 mask;
    u128 cnt;
};

static void dedup128(std::vector<State128>& v) {
    std::sort(v.begin(), v.end(), [](const State128& a, const State128& b) {
        return a.mask < b.mask;
    });
    size_t w = 0;
    for (size_t i = 0; i < v.size(); ++i) {
        if (w > 0 && v[i].mask == v[w - 1].mask) {
            v[w - 1].cnt += v[i].cnt;
        } else {
            v[w++] = v[i];
        }
    }
    v.resize(w);
}

// Compact 20-byte state valid for masks in [0, 2^64) and counts < 2^96 (n <= 95).
#pragma pack(push, 1)
struct State64 {
    u64 mask;
    u64 lo;
    uint32_t hi;

    inline u128 get_cnt() const {
        return (static_cast<u128>(hi) << 64) | lo;
    }
    inline void set_cnt(u128 c) {
        lo = static_cast<u64>(c);
        hi = static_cast<uint32_t>(c >> 64);
    }
    inline void add_cnt(u128 c) {
        set_cnt(get_cnt() + c);
    }
};
#pragma pack(pop)

// LSD radix sort on 64-bit mask using only active bits (up to max_bits <= 64).
static void radix_sort_and_dedup(std::vector<State64>& v, std::vector<State64>& tmp, int max_bits) {
    size_t n = v.size();
    if (n <= 1) return;
    if (n < 4096) {
        std::sort(v.begin(), v.end(), [](const State64& a, const State64& b) {
            return a.mask < b.mask;
        });
    } else {
        tmp.resize(n);
        constexpr int RADIX = 11;
        constexpr size_t BUCKETS = 1ULL << RADIX;
        constexpr u64 BMASK = BUCKETS - 1;
        size_t counts[BUCKETS];
        int passes = (max_bits + RADIX - 1) / RADIX;
        std::vector<State64>* src = &v;
        std::vector<State64>* dst = &tmp;
        for (int p = 0; p < passes; ++p) {
            int shift = p * RADIX;
            std::fill(counts, counts + BUCKETS, 0);
            const State64* sp = src->data();
            for (size_t i = 0; i < n; ++i) {
                counts[(sp[i].mask >> shift) & BMASK]++;
            }
            // Skip trivial pass where all elements land in one bucket.
            bool single = false;
            size_t sum = 0;
            for (size_t b = 0; b < BUCKETS; ++b) {
                size_t c = counts[b];
                if (c == n) {
                    single = true;
                    break;
                }
                counts[b] = sum;
                sum += c;
            }
            if (single) continue;
            State64* dp = dst->data();
            for (size_t i = 0; i < n; ++i) {
                dp[counts[(sp[i].mask >> shift) & BMASK]++] = sp[i];
            }
            std::swap(src, dst);
        }
        if (src != &v) v.swap(tmp);
    }
    size_t w = 0;
    for (size_t i = 0; i < n; ++i) {
        if (w > 0 && v[i].mask == v[w - 1].mask) {
            v[w - 1].add_cnt(v[i].get_cnt());
        } else {
            v[w++] = v[i];
        }
    }
    v.resize(w);
}

static inline u128 score_tail64(u64 base_mask, u128 cnt, const int* tail, int tlen,
                                int T, u64 probe_mask, int r_size) {
    u64 masks[16];
    masks[0] = base_mask;
    int total = 1 << tlen;
    u128 acc = 0;
    for (int b = 0; b < total; ++b) {
        u64 m = masks[b];
        int lsb = __builtin_ctz(static_cast<unsigned>(b));
        if (b > 0) {
            int x = tail[lsb];
            u64 prev = masks[b ^ (1 << lsb)];
            if (prev == UINT64_MAX) {
                masks[b] = UINT64_MAX;
                continue;
            }
            // Bit T is represented outside u64 only if T - x >= 64, impossible here since keep <= 63
            if (T - x < 64 && ((prev >> (T - x)) & 1ULL)) {
                masks[b] = UINT64_MAX;
                continue;
            }
            u64 shifted = (x < 64) ? (prev << x) : 0ULL;
            m = prev | shifted;
            masks[b] = m;
        }
        int forbid = __builtin_popcountll(m & probe_mask);
        acc += cnt << (r_size - forbid);
    }
    return acc;
}

static u128 solve_a366130(int n, bool mode_b, size_t& peak_states) {
    peak_states = 1;
    if (n <= 1) return 0;
    if (n > 94) throw std::runtime_error("n > 94 exceeds State64 96-bit count width");
    const int T = n + 1;
    const int m = mode_b ? std::min(n, n / 2 + 1) : (n / 2);
    const int r_size = n - m;

    std::vector<int> order;
    order.reserve(m);
    for (int x = 1; x <= m; ++x) order.push_back(x);
    if (mode_b) {
        // Swap disjoint adjacent pairs (1,2), (3,4), ... for an independent DP trajectory.
        for (size_t i = 0; i + 1 < order.size(); i += 2) {
            std::swap(order[i], order[i + 1]);
        }
    }

    // suffix_min[i] = smallest element strictly after index i in order u R.
    std::vector<int> suffix_min(m);
    for (int i = 0; i < m; ++i) {
        int mn = (r_size > 0) ? (m + 1) : (T + 1);
        for (int j = i + 1; j < m; ++j) mn = std::min(mn, order[j]);
        suffix_min[i] = mn;
    }

    // Reserve up to 3 largest tail steps for in-register evaluation (when mask fits in u64).
    int dp_steps = m;
    if (!mode_b && m >= 6 && (T - 1) < 64 + order[m - 4]) {
        // Ensure after step m-4, keep_top = T - suffix_min[m-4] <= 63.
        if (T - suffix_min[m - 4] <= 63) {
            dp_steps = m - 3;
        }
    } else if (mode_b && m >= 6 && (T - suffix_min[m - 3] <= 63)) {
        dp_steps = m - 2;
    }

    bool in64 = false;
    std::vector<State128> dp128 = {{static_cast<u128>(1), static_cast<u128>(1)}};
    std::vector<State64> dp64, next64, tmp64;
    int cur_bits = 1;

    for (int i = 0; i < dp_steps; ++i) {
        int x = order[i];
        int keep_top = std::min(T - 1, T - suffix_min[i]);
        if (keep_top < 0) keep_top = 0;

        if (!in64) {
            u128 keep_mask = (keep_top >= 127) ? ~static_cast<u128>(0)
                                               : ((static_cast<u128>(1) << (keep_top + 1)) - 1);
            std::vector<State128> nxt;
            nxt.reserve(dp128.size() * 2);
            for (const auto& st : dp128) {
                u128 m0 = st.mask & keep_mask;
                nxt.push_back({m0, st.cnt});
                if (!((st.mask >> (T - x)) & 1)) {
                    u128 m1 = (st.mask | (st.mask << x)) & keep_mask;
                    nxt.push_back({m1, st.cnt});
                }
            }
            dedup128(nxt);
            peak_states = std::max(peak_states, nxt.size());
            if (keep_top <= 63 && (T - (i + 1 < dp_steps ? order[i + 1] : T)) <= 63) {
                dp64.resize(nxt.size());
                for (size_t k = 0; k < nxt.size(); ++k) {
                    dp64[k].mask = static_cast<u64>(nxt[k].mask);
                    dp64[k].set_cnt(nxt[k].cnt);
                }
                dp128.clear();
                dp128.shrink_to_fit();
                in64 = true;
                cur_bits = keep_top + 1;
            } else {
                dp128.swap(nxt);
            }
        } else {
            u64 keep_mask = (keep_top >= 63) ? UINT64_MAX : ((1ULL << (keep_top + 1)) - 1ULL);
            int check_bit = T - x;
            next64.clear();
            next64.reserve(dp64.size() * 2);
            for (const auto& st : dp64) {
                State64 s0 = st;
                s0.mask &= keep_mask;
                next64.push_back(s0);
                if (check_bit >= 64 || !((st.mask >> check_bit) & 1ULL)) {
                    State64 s1 = st;
                    s1.mask = (st.mask | (st.mask << x)) & keep_mask;
                    next64.push_back(s1);
                }
            }
            radix_sort_and_dedup(next64, tmp64, keep_top + 1);
            dp64.swap(next64);
            peak_states = std::max(peak_states, dp64.size());
            cur_bits = keep_top + 1;
        }
    }

    u128 avoiding = 0;
    if (!in64) {
        u128 probe_mask = 0;
        for (int y = m + 1; y <= n; ++y) probe_mask |= (static_cast<u128>(1) << (T - y));
        for (const auto& st : dp128) {
            int forbid = popcount128(st.mask & probe_mask);
            avoiding += st.cnt << (r_size - forbid);
        }
    } else {
        u64 probe_mask = 0;
        for (int y = m + 1; y <= n; ++y) {
            int bit = T - y;
            if (bit < 64) probe_mask |= (1ULL << bit);
        }
        int tlen = m - dp_steps;
        int tail[4] = {0, 0, 0, 0};
        for (int j = 0; j < tlen; ++j) tail[j] = order[dp_steps + j];

        int nthreads = omp_get_max_threads();
        std::vector<u128> partial(nthreads, 0);
        const size_t sz = dp64.size();
        #pragma omp parallel
        {
            int tid = omp_get_thread_num();
            u128 local = 0;
            #pragma omp for schedule(static)
            for (size_t i = 0; i < sz; ++i) {
                local += score_tail64(dp64[i].mask, dp64[i].get_cnt(), tail, tlen, T, probe_mask, r_size);
            }
            partial[tid] = local;
        }
        for (u128 p : partial) avoiding += p;
    }

    u128 total_subsets = static_cast<u128>(1) << n;
    if (avoiding > total_subsets) throw std::runtime_error("avoiding > 2^n");
    return total_subsets - avoiding;
}

static u64 brute_a366130(int n) {
    int T = n + 1;
    u64 hit = 0;
    u64 total = 1ULL << n;
    for (u64 mask = 0; mask < total; ++mask) {
        uint32_t dp = 1u;
        for (int i = 0; i < n; ++i) {
            if ((mask >> i) & 1ULL) dp |= (dp << (i + 1));
        }
        if ((dp >> T) & 1u) ++hit;
    }
    return hit;
}

int main(int argc, char** argv) {
    int max_n = (argc >= 2) ? std::stoi(argv[1]) : 68;
    int max_secs = (argc >= 3) ? std::stoi(argv[2]) : 120;
    int verify_b_max = (argc >= 4) ? std::stoi(argv[3]) : max_n;
    std::string out_file = (argc >= 5) ? argv[4] : "discoveries/a366130_results.txt";
    omp_set_num_threads(2);

    const std::vector<u64> OEIS = {
        0ULL, 0ULL, 1ULL, 2ULL, 7ULL, 15ULL, 38ULL, 79ULL, 184ULL, 378ULL, 823ULL,
        1682ULL, 3552ULL, 7208ULL, 14948ULL, 30154ULL, 61698ULL, 124302ULL, 252125ULL,
        506521ULL, 1022768ULL, 2051555ULL, 4127633ULL, 8272147ULL, 16607469ULL,
        33258510ULL, 66680774ULL, 133467385ULL, 267349211ULL, 535007304ULL,
        1071020315ULL, 2142778192ULL, 4288207796ULL
    };

    for (int n = 0; n <= 18; ++n) {
        size_t pk = 0;
        u64 bf = brute_a366130(n);
        u128 fast = solve_a366130(n, false, pk);
        if (fast != bf) throw std::runtime_error("Brute-force mismatch at n=" + std::to_string(n));
    }
    std::cout << "Brute-force self-test passed for n = 0..18.\n" << std::flush;

    std::ofstream fout(out_file);
    auto t_start = std::chrono::steady_clock::now();
    auto deadline = t_start + std::chrono::seconds(max_secs);

    for (int n = 0; n <= max_n; ++n) {
        if (std::chrono::steady_clock::now() > deadline && n > 60) {
            std::cout << "Time budget reached cleanly before n=" << n << ".\n";
            break;
        }
        auto t0 = std::chrono::steady_clock::now();
        size_t pkA = 0, pkB = 0;
        u128 valA = solve_a366130(n, false, pkA);
        if (n < static_cast<int>(OEIS.size()) && valA != OEIS[n]) {
            throw std::runtime_error("OEIS mismatch at n=" + std::to_string(n));
        }
        bool checkedB = false;
        if (n <= verify_b_max) {
            u128 valB = solve_a366130(n, true, pkB);
            if (valB != valA) {
                throw std::runtime_error("Solver B mismatch at n=" + std::to_string(n));
            }
            checkedB = true;
        }
        // Check tail of Corneth's A365377(56..60) => A366130(55..59) = 2^n - A365377(n+1)
        const std::pair<int, u64> cor[] = {
            {55, 215685397166ULL}, {56, 305972128502ULL}, {57, 517798303502ULL},
            {58, 739761886992ULL}, {59, 1243531600988ULL}
        };
        for (auto [cn, cval] : cor) {
            if (n == cn && ((static_cast<u128>(1) << n) - valA) != cval) {
                throw std::runtime_error("A365377 cross-check mismatch at n=" + std::to_string(n));
            }
        }

        u128 comp = (static_cast<u128>(1) << n) - valA;
        fout << n << " " << u128_to_str(valA) << "\n";
        fout.flush();

        double dt = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        double tot = std::chrono::duration<double>(std::chrono::steady_clock::now() - t_start).count();
        if (n <= 6 || n == 32 || n >= 55 || n % 5 == 0) {
            std::cout << "n=" << n << " a(n)=" << u128_to_str(valA)
                      << " (A365377(" << (n + 1) << ")=" << u128_to_str(comp) << ")"
                      << " pkA=" << pkA
                      << (checkedB ? (" pkB=" + std::to_string(pkB)) : "")
                      << " dt=" << dt << "s total=" << tot << "s\n"
                      << std::flush;
        }
        // Safety cap against exhausting 7.8 GiB RAM (20 bytes/state * ~3x working set)
        if (pkA > 45000000ULL) {
            std::cout << "Memory guard reached cleanly at n=" << n << " (pkA=" << pkA << ").\n";
            break;
        }
    }
    return 0;
}
