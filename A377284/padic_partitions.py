"""Exact p-adic Carry-DP solver for unit-fraction partition sequences:
  - A378271: Partitions of 1 into {1/1^3, 1/2^3, ..., 1/n^3}  (OEIS known: n=1..13)
  - A378269: Partitions of 1 into {1/1, 1/3, ..., 1/(2n-1)}   (OEIS known: n=1..34)
  - A377284: Partitions of 1 into {1/1^n, 1/2^n, ..., 1/n^n}  (OEIS known: n=1..8)

Mathematical basis (p-adic Valuation & Base-p Carry Digit-DP):
  In sum_{i=1}^m c_i / d_i = 1 (c_i >= 0 integers), let p be a prime dividing L = lcm(d_i),
  e = max_i v_p(d_i), S = {i : v_p(d_i) == e}, and e2 = max_{i not in S} v_p(d_i) (< e).
  Multiplying the equation by L / p^(e - e2) clears denominators of all i not in S, proving
      v_p( sum_{i in S} c_i / d_i ) >= -e2.
  Setting L_S = lcm_{i in S}(d_i), w_i = L_S / d_i (note gcd(w_i, p) = 1 and w_i <= D_new),
  we must have p^(e - e2) | sum_{i in S} w_i c_i, collapsing S onto a single polynomial of
  degree <= D_new = L_S / p^(e - e2).
  When S consists of raw coins c_i >= 0, expanding each c_i in base p across (e - e2) digits
  tracks only the carry in [0, sum w_i), avoiding materializing L_S altogether.
"""

from __future__ import annotations

import json
import time
from collections import defaultdict
from math import lcm
from typing import Dict, Iterable, List, Set, Tuple


def vp(n: int, p: int) -> int:
    c = 0
    while n % p == 0:
        n //= p
        c += 1
    return c


def prime_factors(n: int) -> Set[int]:
    out: Set[int] = set()
    d = 2
    while d * d <= n:
        if n % d == 0:
            out.add(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        out.add(n)
    return out


def convolve_trunc(A: List[int], B: List[int], limit: int) -> List[int]:
    if not A or not B:
        return [0]
    A = A[: limit + 1]
    B = B[: limit + 1]
    if len(A) > len(B):
        A, B = B, A
    la, lb = len(A), len(B)
    top = min(limit, la + lb - 2)
    if la * lb <= 4096:
        out = [0] * (top + 1)
        for i, a in enumerate(A):
            if a == 0 or i > top:
                continue
            end = min(lb - 1, top - i)
            for j in range(end + 1):
                out[i + j] += a * B[j]
        return out

    max_a = max(A)
    max_b = max(B)
    if max_a == 0 or max_b == 0:
        return [0] * (top + 1)
    max_coeff = max_a * max_b * la
    nbytes = (max_coeff.bit_length() + 8) // 8
    buf_a = bytearray(la * nbytes)
    for i, a in enumerate(A):
        if a:
            buf_a[i * nbytes : (i + 1) * nbytes] = a.to_bytes(nbytes, "little")
    buf_b = bytearray(lb * nbytes)
    for j, b in enumerate(B):
        if b:
            buf_b[j * nbytes : (j + 1) * nbytes] = b.to_bytes(nbytes, "little")
    prod = int.from_bytes(buf_a, "little") * int.from_bytes(buf_b, "little")
    total_len = la + lb - 1
    prod_bytes = prod.to_bytes(total_len * nbytes, "little")
    mv = memoryview(prod_bytes)
    return [int.from_bytes(mv[k * nbytes : (k + 1) * nbytes], "little") for k in range(top + 1)]


def multiply_geom_trunc(P: List[int], w: int, p: int) -> List[int]:
    """Multiply polynomial P(x) by (1 + x^w + x^(2w) + ... + x^((p-1)w)) in O(|P| + p*w) time
    using sliding window sums modulo w!"""
    # (1 + x^w + ... + x^((p-1)w)) = (1 - x^(p*w)) / (1 - x^w)
    n = len(P)
    pw = p * w
    out_len = n + (p - 1) * w
    out = [0] * out_len
    for i in range(out_len):
        val = P[i] if i < n else 0
        if i >= w:
            val += out[i - w]
        if i >= pw and i - pw < n:
            val -= P[i - pw]
        out[i] = val
    return out


def count_partitions_padic(denoms: Iterable[int], reverse_tiebreak: bool = False) -> int:
    raw_coins: Dict[int, int] = defaultdict(int)
    for d in denoms:
        raw_coins[d] += 1
    polys: Dict[int, List[int]] = {}

    while True:
        all_ds = (set(raw_coins.keys()) | set(polys.keys())) - {1}
        if not all_ds:
            poly1 = polys.get(1, [1])
            for _ in range(raw_coins.get(1, 0)):
                poly1 = convolve_trunc(poly1, [1, 1], 1)
            return poly1[1] if len(poly1) > 1 else 0

        primes: Set[int] = set()
        for d in all_ds:
            primes |= prime_factors(d)

        # Free singleton raw-coin reductions: O(1) time & memory
        did_free = False
        for p in sorted(primes, reverse=not reverse_tiebreak):
            all_present = set(raw_coins.keys()) | set(polys.keys())
            vals = {d: vp(d, p) for d in all_present}
            e = max(vals.values())
            if e == 0:
                continue
            S = [d for d, v in vals.items() if v == e]
            if len(S) == 1 and S[0] in raw_coins and raw_coins[S[0]] == 1 and S[0] not in polys:
                d0 = S[0]
                e2 = max([v for v in vals.values() if v < e] or [0])
                del raw_coins[d0]
                raw_coins[d0 // (p ** (e - e2))] += 1
                did_free = True
                break
        if did_free:
            continue

        all_present = set(raw_coins.keys()) | set(polys.keys())
        best = None
        for p in primes:
            vals = {d: vp(d, p) for d in all_present}
            e = max(vals.values())
            if e == 0:
                continue
            S = [d for d, v in vals.items() if v == e]
            e2 = max([v for v in vals.values() if v < e] or [0])
            L_S = 1
            for d in S:
                L_S = lcm(L_S, d)
            delta = e - e2
            D_new = L_S // (p ** delta)
            has_poly = any(d in polys for d in S)
            eff_size = L_S if has_poly else D_new
            tie = p if reverse_tiebreak else -p
            score = (has_poly, eff_size, tie)
            if best is None or score < best[0]:
                best = (score, p, e, e2, S, L_S, D_new)

        _, p, e, e2, S, L_S, D_new = best
        delta = e - e2

        raw_weights: List[int] = []
        poly_items: List[Tuple[int, List[int]]] = []
        for d in S:
            w = L_S // d
            if d in raw_coins:
                raw_weights.extend([w] * raw_coins.pop(d))
            if d in polys:
                poly_items.append((w, polys.pop(d)))

        if not poly_items:
            carry = [1]
            for _ in range(delta):
                for w in raw_weights:
                    carry = multiply_geom_trunc(carry, w, p)
                carry = carry[0::p]
            dp = [0] * (D_new + 1)
            for i in range(min(len(carry), D_new + 1)):
                dp[i] = carry[i]
            for w in raw_weights:
                for s in range(w, D_new + 1):
                    dp[s] += dp[s - w]
        else:
            dp_full = [1]
            for w, P in poly_items:
                if w == 1:
                    scaled = P[: L_S + 1]
                else:
                    scaled = [0] * (min(L_S, (len(P) - 1) * w) + 1)
                    for idx, val in enumerate(P):
                        if idx * w <= L_S:
                            scaled[idx * w] = val
                dp_full = convolve_trunc(dp_full, scaled, L_S)
            if len(dp_full) < L_S + 1:
                dp_full.extend([0] * (L_S + 1 - len(dp_full)))
            for w in raw_weights:
                for s in range(w, L_S + 1):
                    dp_full[s] += dp_full[s - w]
            step = p ** delta
            dp = dp_full[0::step]

        if D_new in polys:
            polys[D_new] = convolve_trunc(polys[D_new], dp, D_new)
        else:
            polys[D_new] = dp


OEIS_A378271 = [1, 2, 3, 11, 12, 435, 436, 6748, 42360, 1252676, 1252677, 302302546, 302302547]
OEIS_A378269 = [
    1, 2, 3, 4, 7, 8, 9, 28, 29, 30, 90, 91, 150, 294, 295, 296, 659, 2818, 2819,
    4815, 4816, 4817, 26648, 26649, 38880, 55745, 55746, 247660, 322628, 322629,
    322630, 1942493, 7597991, 7597992,
]
OEIS_A377284 = [1, 2, 3, 19, 36, 522332, 6117036, 1183731130981]
OEIS_A378270 = [
    1, 2, 3, 7, 8, 58, 59, 259, 664, 3427, 3428, 73351, 73352, 298785, 7060868,
    43070304, 43070305, 901194373, 901194374, 32808600352, 1204438945226,
    2459587779124, 2459587779125, 96010353352980,
]
MAX_N_A378270 = 76
RESULTS_PATH = "/home/antigravity/erdos_straus_lab/discoveries/python_padic_results.json"


def main_squares() -> None:
    """Computes A378270 (squares 1/k^2) n=1..MAX_N_A378270 and merges into the results JSON."""
    try:
        with open(RESULTS_PATH) as f:
            results = json.load(f)
    except FileNotFoundError:
        results = {}
    results["A378270"] = {}
    print(f"=== Computing A378270 (squares 1/k^2) n=1..{MAX_N_A378270} ===")
    t0 = time.time()
    for n in range(1, MAX_N_A378270 + 1):
        v = count_partitions_padic([k * k for k in range(1, n + 1)])
        if n <= len(OEIS_A378270):
            assert v == OEIS_A378270[n - 1], f"Mismatch at A378270({n}): {v} != {OEIS_A378270[n-1]}"
        results["A378270"][str(n)] = str(v)
        if n % 4 == 0 or n >= 70:
            print(f"  n={n:2d}: {v}  (elapsed {time.time()-t0:.2f}s)", flush=True)
        with open(RESULTS_PATH, "w") as f:
            json.dump(results, f, indent=2)
    print("Saved A378270 into discoveries/python_padic_results.json")


def main() -> None:
    results = {"A378271": {}, "A378269": {}, "A377284": {}}

    print("=== Computing A378271 (cubes 1/k^3) n=1..44 ===")
    t0 = time.time()
    for n in range(1, 45):
        v = count_partitions_padic([k ** 3 for k in range(1, n + 1)])
        if n <= len(OEIS_A378271):
            assert v == OEIS_A378271[n - 1], f"Mismatch at A378271({n}): {v} != {OEIS_A378271[n-1]}"
        results["A378271"][n] = str(v)
        if n in (13, 14, 20, 30, 35, 40, 44):
            print(f"  n={n:2d}: {v}  (elapsed {time.time()-t0:.2f}s)", flush=True)

    print("\n=== Computing A378269 (odd 1/(2k-1)) n=1..100 ===")
    t0 = time.time()
    for n in range(1, 101):
        v = count_partitions_padic([2 * k - 1 for k in range(1, n + 1)])
        if n <= len(OEIS_A378269):
            assert v == OEIS_A378269[n - 1], f"Mismatch at A378269({n}): {v} != {OEIS_A378269[n-1]}"
        results["A378269"][n] = str(v)
        if n in (34, 35, 36, 40, 50, 60, 75, 90, 100):
            print(f"  n={n:3d}: {v}  (elapsed {time.time()-t0:.2f}s)", flush=True)

    print("\n=== Computing A377284 (1/k^n) n=1..11 ===")
    t0 = time.time()
    for n in range(1, 12):
        v = count_partitions_padic([k ** n for k in range(1, n + 1)])
        if n <= len(OEIS_A377284):
            assert v == OEIS_A377284[n - 1], f"Mismatch at A377284({n}): {v} != {OEIS_A377284[n-1]}"
        results["A377284"][n] = str(v)
        print(f"  n={n:2d}: {v}  (elapsed {time.time()-t0:.2f}s)", flush=True)

    with open("/home/antigravity/erdos_straus_lab/discoveries/python_padic_results.json", "w") as f:
        json.dump(results, f, indent=2)
    print("\nSaved all verified Python p-adic results to discoveries/python_padic_results.json!")


if __name__ == "__main__":
    import sys

    if len(sys.argv) > 1 and sys.argv[1] == "squares":
        main_squares()
    else:
        main()
