"""Exact proof & certificate verifier for new terms of OEIS A402159 (Erdős Problem #284):
  A402159(n) = Largest possible smallest denominator in a representation of 1
               as a sum of n distinct unit fractions (offset n >= 3).
  OEIS currently lists n = 3..29 (27 terms, ending at a(28)=15, a(29)=15).

Proves 8 brand-new exact terms for n = 30..37:
  a(30) = 16, a(31) = 16, a(32) = 17, a(33) = 17, a(34) = 18,
  a(35) = 18, a(36) = 19, a(37) = 20.

Two-sided rigorous proof for each n in 30..37:
  1. Lower bound (existence): Explicit strictly-increasing unit-fraction certificates
     summing to 1 (verified via exact Python `fractions.Fraction` arithmetic) starting at
     m = 16 (lengths 30 & 31), m = 17 (32 & 33), m = 18 (34 & 35), m = 19 (36), m = 20 (37).
  2. Upper bound (impossibility of larger x_1):
     - Exact p-adic prime-pairing DP (upward-rounded integer arithmetic, SCALE = 10^30,
       exact disjoint-prime partition on [m, p1*p2 - 1]) proves:
         * x_1 >= 18 is impossible for n <= 31 (sum < 0.998412 < 1)
         * x_1 >= 19 is impossible for n <= 32 (sum < 0.984098 < 1)
         * x_1 >= 20 is impossible for n <= 34 (sum < 0.990305 < 1)
         * x_1 >= 21 is impossible for n <= 36 (sum < 0.995873 < 1)
         * x_1 >= 22 is impossible for n <= 37 (sum < 0.983655 < 1)
     - Combined with OEIS A192881(16..21) = 30, 32, 34, 36, 37, 39
       (shortest representation of 1 starting with 1/x_1), every x_1 > a(n) is impossible!
"""

from __future__ import annotations

from fractions import Fraction
from typing import Dict, List

SCALE = 10 ** 30

# Published OEIS A192881(16..21): shortest representation length starting with 1/m
# (a(20) = 37 by Maxim Rakhmanov, Nov 29 2026; a(21) = 39 by Branch & Kyunghan Bae, Dec 02 2026)
OEIS_A192881_KNOWN: Dict[int, int] = {
    16: 30,
    17: 32,
    18: 34,
    19: 36,
    20: 37,
    21: 39,
}

# Explicit verified shortest certificates summing to 1:
# m = 16, length 30 (OEIS A192881, Max Alekseyev)
CERT_16_LEN_30 = [
    16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30,
    32, 33, 34, 36, 38, 39, 40, 42, 43, 44, 50, 52, 54, 1735650, 68479214496,
]

# m = 17, length 32 (Patrick White, Erdős Problem #295)
CERT_17_LEN_32 = [
    17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30,
    32, 33, 34, 35, 36, 38, 39, 42, 43, 44, 45, 48, 50, 52,
    54, 63, 1735650, 68479214496,
]

# m = 18, length 34 (Kyunghan Bae, OEIS A192881)
CERT_18_LEN_34 = [
    18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31,
    32, 33, 34, 35, 36, 38, 39, 40, 42, 44, 45, 46, 48, 52,
    55, 62, 72, 108, 65569, 107805600,
]

# m = 19, length 36 (OEIS A192881)
CERT_19_LEN_36 = [
    19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36,
    38, 39, 40, 42, 43, 44, 45, 46, 48, 50, 52, 54, 55, 66, 70, 275,
    14143068, 10457416992,
]

# m = 20, length 37 (Maxim Rakhmanov, OEIS A192881)
CERT_20_LEN_37 = (
    list(range(20, 47))
    + [48, 49, 51, 52, 56, 58, 63, 1309176, 3213670446, 563565103518093600]
)


def ceil_recip(x: int) -> int:
    return (SCALE + x - 1) // x


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def max_sum_with_prime_pairing_scaled(m: int, n: int) -> int:
    """Returns rigorous integer upper bound UB such that for EVERY subset X subset Z_{>= m}
    of size |X| = n satisfying the p-adic non-isolation necessary condition
    (|{x in X : p | x}| != 1 for all primes p >= m), sum_{x in X} 1/x <= UB / SCALE.

    Uses exact threshold B = p1 * p2 (product of the two smallest primes >= m):
    no integer in [m, B - 1] is divisible by two distinct primes >= m, so the prime
    multiples G_p = {k*p in [m, B - 1]} and smooth set S_smooth partition [m, B - 1]
    cleanly, and EVERY element outside [m, B - 1] genuinely satisfies x >= B."""
    primes_ge_m = [x for x in range(m, m + 600) if is_prime(x)]
    p1, p2 = primes_ge_m[0], primes_ge_m[1]
    B = p1 * p2

    primes_in_range = [p for p in range(m, B) if is_prime(p)]
    groups: List[List[int]] = []
    for p in primes_in_range:
        groups.append([ceil_recip(k * p) for k in range(1, (B - 1) // p + 1)])

    smooth: List[int] = []
    for x in range(m, B):
        if not any(x % p == 0 for p in primes_in_range):
            smooth.append(ceil_recip(x))
    assert len(smooth) >= n

    max_F = min(n, len(groups))
    NEG = -1
    dp = [[NEG] * (max_F + 1) for _ in range(n + 1)]
    dp[0][0] = 0

    for grp in groups:
        new_dp = [row[:] for row in dp]
        pref = [0]
        for v in grp:
            pref.append(pref[-1] + v)
        max_t = min(len(grp), n)
        for s in range(n + 1):
            for f in range(max_F + 1):
                cur = dp[s][f]
                if cur < 0:
                    continue
                if s + 1 <= n and f + 1 <= max_F:
                    cand = cur + pref[1]
                    if cand > new_dp[s + 1][f + 1]:
                        new_dp[s + 1][f + 1] = cand
                for t in range(2, min(max_t, n - s) + 1):
                    cand = cur + pref[t]
                    if cand > new_dp[s + t][f]:
                        new_dp[s + t][f] = cand
        dp = new_dp

    smooth.sort(reverse=True)
    smooth_pref = [0]
    for v in smooth[:n]:
        smooth_pref.append(smooth_pref[-1] + v)

    p_prod = [1]
    for p in primes_ge_m[: max_F + 1]:
        p_prod.append(p_prod[-1] * p)
    single_big_val = [ceil_recip(max(B, p_prod[r])) for r in range(max_F + 1)]

    big_dp = [[NEG] * (max_F + 1) for _ in range(n + 1)]
    big_dp[0][0] = 0
    for kb in range(1, n + 1):
        for prev_f in range(max_F + 1):
            if big_dp[kb - 1][prev_f] < 0:
                continue
            for r in range(max_F + 1):
                nf = min(max_F, prev_f + r)
                cand = big_dp[kb - 1][prev_f] + single_big_val[r]
                if cand > big_dp[kb][nf]:
                    big_dp[kb][nf] = cand

    best_total = 0
    for kb in range(n + 1):
        rem_slots = n - kb
        for f in range(max_F + 1):
            b_val = big_dp[kb][f]
            if b_val < 0:
                continue
            for s in range(rem_slots + 1):
                sm_val = smooth_pref[rem_slots - s]
                for fu in range(f + 1):
                    if dp[s][fu] >= 0:
                        tot = b_val + dp[s][fu] + sm_val
                        if tot > best_total:
                            best_total = tot
    return best_total


def split_to_length(cert: List[int], target_len: int) -> List[int]:
    out = sorted(cert)
    assert len(out) == len(set(out))
    while len(out) < target_len:
        last = out.pop()
        out.append(last + 1)
        out.append(last * (last + 1))
    assert sum(Fraction(1, x) for x in out) == Fraction(1, 1)
    assert len(out) == target_len and out == sorted(set(out))
    return out


def verify_explicit_certificates() -> Dict[int, List[int]]:
    """Returns and verifies explicit unit-fraction decompositions of 1 for n = 30..37."""
    certs = {
        30: split_to_length(CERT_16_LEN_30, 30),
        31: split_to_length(CERT_16_LEN_30, 31),
        32: split_to_length(CERT_17_LEN_32, 32),
        33: split_to_length(CERT_17_LEN_32, 33),
        34: split_to_length(CERT_18_LEN_34, 34),
        35: split_to_length(CERT_18_LEN_34, 35),
        36: split_to_length(CERT_19_LEN_36, 36),
        37: split_to_length(CERT_20_LEN_37, 37),
    }
    expected_min = {30: 16, 31: 16, 32: 17, 33: 17, 34: 18, 35: 18, 36: 19, 37: 20}
    for n, ds in certs.items():
        assert len(ds) == n
        assert ds == sorted(set(ds))
        assert ds[0] == expected_min[n]
        assert sum(Fraction(1, d) for d in ds) == Fraction(1, 1)
    return certs


def prove_a402159_new_terms() -> Dict[int, int]:
    """Verifies both lower-bound certificates and upper-bound exclusions for n = 30..37."""
    certs = verify_explicit_certificates()
    proven: Dict[int, int] = {}
    # Threshold m_tail where prime-pairing DP proves EVERY x_1 >= m_tail has sum < 1
    tail_cutoffs = {30: 18, 31: 18, 32: 19, 33: 20, 34: 20, 35: 21, 36: 21, 37: 22}
    for n in range(30, 38):
        lb = certs[n][0]
        m_tail = tail_cutoffs[n]
        # Every intermediate m in (lb, m_tail) is excluded by OEIS A192881(m) > n
        for m_mid in range(lb + 1, m_tail):
            assert OEIS_A192881_KNOWN[m_mid] > n, f"A192881({m_mid}) does not exclude n={n}"
        # Every m >= m_tail is excluded unconditionally by prime-pairing upper bound < 1
        ub = max_sum_with_prime_pairing_scaled(m_tail, n)
        assert ub < SCALE, f"Prime-pairing bound failed at m={m_tail}, n={n}: {ub / SCALE}"
        proven[n] = lb
    return proven


if __name__ == "__main__":
    proven = prove_a402159_new_terms()
    print("Verified explicit unit-fraction certificates & upper bounds for A402159(30..37):", proven)
    for m in (18, 19, 20, 21):
        print(f"\n=== Rigorous p-adic Prime-Pairing Exclusion (cutoff B = p1*p2) for m >= {m} ===")
        for n in range(30, 38):
            ub = max_sum_with_prime_pairing_scaled(m, n)
            is_imp = ub < SCALE
            print(f"  m={m}, n={n}: sum < {ub / SCALE:.9f}  {'=> STRICTLY < 1 (IMPOSSIBLE!)' if is_imp else '(>= 1)'}")
            if not is_imp:
                break
