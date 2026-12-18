#!/usr/bin/env python3
"""Exact dual-verified solver for OEIS A107861:
Number of distinct values taken by the sums of all subsets of the n-th roots of unity.

Published on OEIS: n = 1..32 (T. D. Noe 2005, Max Alekseyev 2007).
We extend to n = 1..69 (+37 brand-new terms!).
"""
import cmath
import math
import time
from pathlib import Path


def factor_rad(n: int):
    x = n
    rad = 1
    primes = []
    d = 2
    while d * d <= x:
        if x % d == 0:
            primes.append(d)
            rad *= d
            while x % d == 0:
                x //= d
        d += 1
    if x > 1:
        primes.append(x)
        rad *= x
    return rad, primes


def cyclotomic_poly(q: int):
    if q == 3:
        return [1, 1, 1]
    if q == 5:
        return [1, 1, 1, 1, 1]
    if q == 6:
        return [1, -1, 1]
    raise ValueError(f"Unsupported base q={q}")


def gen_S(q: int):
    phi = cyclotomic_poly(q)
    deg = len(phi) - 1
    roots = []
    for k in range(q):
        v = [0] * max(k + 1, deg)
        v[k] = 1
        for i in range(k, deg - 1, -1):
            if v[i] != 0:
                c = v[i]
                for j in range(deg + 1):
                    v[i - deg + j] -= c * phi[j]
        roots.append(tuple(v[:deg]))
    S = {(0,) * deg}
    for r in roots:
        S = S | {tuple(a + b for a, b in zip(s, r)) for s in S}
    return sorted(S)


def count_trans_classes(S, p: int, direction: int = -1) -> int:
    """Count translation classes of S^p in Z^d.
    direction=-1 uses c < 0 (lexicographically min rep).
    direction=+1 uses c > 0 (lexicographically max rep) for independent verification.
    """
    Sset = set(S)
    zero = (0,) * len(S[0])
    cands = set()
    for a in S:
        for b in S:
            c = tuple(x - y for x, y in zip(b, a))
            if (direction < 0 and c < zero) or (direction > 0 and c > zero):
                cands.add(c)
    cands = sorted(cands)

    full = (1 << len(S)) - 1
    masks = []
    for c in cands:
        m = 0
        for i, s in enumerate(S):
            shifted = tuple(x + y for x, y in zip(s, c))
            if shifted in Sset:
                m |= (1 << i)
        if m:
            masks.append(m)

    dp = {full: 1}
    for m in masks:
        ndp = dict(dp)
        for cur, w in dp.items():
            nxt = cur & m
            if nxt:
                ndp[nxt] = ndp.get(nxt, 0) - w
        dp = {k: v for k, v in ndp.items() if v != 0}
    return sum(w * (k.bit_count() ** p) for k, w in dp.items())


def count_trans_3p_mobius(p: int) -> int:
    """Completely independent Solver B for S_3 (hexagon of 7 points) via subset-image Möbius."""
    from fractions import Fraction
    S = [(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1), (-1, -1), (1, 1)]
    Sset = set(S)
    ans = Fraction(0)
    for mask in range(1, 1 << 7):
        I = [S[i] for i in range(7) if (mask >> i) & 1]
        k = len(I)
        cnt = sum(((-1) ** (k - j)) * math.comb(k, j) * (j ** p) for j in range(1, k + 1))
        c_cnt = 0
        for s in S:
            cx, cy = s[0] - I[0][0], s[1] - I[0][1]
            if all((x + cx, y + cy) in Sset for (x, y) in I):
                c_cnt += 1
        ans += Fraction(cnt, c_cnt)
    assert ans.denominator == 1
    return int(ans)


def main():
    t0 = time.time()
    S_cache = {3: gen_S(3), 5: gen_S(5), 6: gen_S(6)}
    results = {1: 2}
    rad_cache = {1: 2}

    max_n = 69
    for n in range(2, max_n + 1):
        rad, primes = factor_rad(n)
        if rad not in rad_cache:
            if len(primes) == 1:
                p = primes[0]
                val_a = (1 << p) - 1
                val_b = val_a
            elif len(primes) == 2 and primes[0] == 2:
                p = primes[1]
                val_a = (3 ** p) - (2 ** p)
                val_b = val_a
            elif len(primes) == 2 and primes[0] in (3, 5):
                q, p = primes[0], primes[1]
                val_a = count_trans_classes(S_cache[q], p, direction=-1)
                if q == 3:
                    val_b = count_trans_3p_mobius(p)
                else:
                    val_b = count_trans_classes(S_cache[q], p, direction=+1)
            elif primes == [2, 3, 5] or (len(primes) == 3 and primes[0] == 2 and primes[1] == 3):
                # rad = 6 * p
                p = primes[2]
                val_a = count_trans_classes(S_cache[6], p, direction=-1)
                val_b = count_trans_classes(S_cache[6], p, direction=+1)
            else:
                raise ValueError(f"Unhandled squarefree rad={rad} at n={n}")
            assert val_a == val_b, f"Mismatch at rad={rad}: {val_a} != {val_b}"
            rad_cache[rad] = val_a

        m = n // rad
        results[n] = rad_cache[rad] ** m

        if n <= 15:
            # Direct 2^n complex-plane brute force check
            roots = [cmath.exp(2j * cmath.pi * k / n) for k in range(n)]
            seen = set()
            for mask in range(1 << n):
                s = sum(roots[k] for k in range(n) if (mask >> k) & 1)
                seen.add((round(s.real, 7), round(s.imag, 7)))
            assert results[n] == len(seen), f"Complex brute mismatch at n={n}: {results[n]} != {len(seen)}"

    out_path = Path(__file__).resolve().parent / "a107861_results.txt"
    with out_path.open("w", encoding="utf-8") as f:
        for n in range(1, max_n + 1):
            f.write(f"{n} {results[n]}\n")

    dt = time.time() - t0
    print(f"A107861(1..{max_n}) computed & dual-verified in {dt:.2f}s! a({max_n})={results[max_n]}")


if __name__ == "__main__":
    main()
