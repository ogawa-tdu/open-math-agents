"""Check the exact-exponent alternatives v_2(v_w(n)) = 0, 1, 2.

Usage: python check_mixed_exponent.py (requires SymPy for factor suggestions).
Every returned factorization and prime is verified below using integer
arithmetic and Lucas' primality criterion; no primality oracle is required
for soundness. The 125 candidates are read from the Lean declaration.
"""
from collections import Counter
from functools import cache
from math import gcd, prod
from pathlib import Path
import re

from sympy import factorint


@cache
def checked_factors(n):
    factors = sorted((int(p), int(e)) for p, e in factorint(n).items())
    if not all(e >= 1 and checked_prime(p) for p, e in factors):
        raise ValueError(f"Invalid prime-power factorization of {n}")
    if prod(p**e for p, e in factors) != n:
        raise ValueError(f"Factors do not multiply to {n}")
    return factors


@cache
def checked_prime(p):
    if p <= 2 or p % 2 == 0:
        return p == 2
    primes = checked_factors(p - 1)
    for a in range(2, p):
        if pow(a, p - 1, p) == 1 and all(
            gcd(pow(a, (p - 1) // q, p) - 1, p) == 1 for q, _ in primes
        ):
            return True
    return False


SMALL_SIMPLE = {3, 5, 7, 19, 31, 223, 607, 7933, 8191, 16381, 19423}
FIXED_OWNERS = {3: 5, 5: 19, 7: 223, 19: 607, 31: 3967}


def obstruction(w, s):
    # If v_2(f)=s, w^(2^s)+1 divides w^f+1 since f/2^s is odd.
    # Each later row is the whole shift p+1 at a known simple odd prime p.
    todo = [(w, w**(2**s) + 1)]
    owners = FIXED_OWNERS.copy()
    while todo:
        source, row_divisor = todo.pop()
        for p, multiplicity in checked_factors(row_divisor):
            # z divides 2^a+1, with 16|a; ord_z(2) is a multiple of 32.
            possible_z = p >= 15292 and p % 3 == 2 and p % 32 == 1
            if p in {2, 3967, w} or possible_z:
                continue
            # All other odd prime divisors of the row must be simple in n.
            if p < 30582 and p not in SMALL_SIMPLE:
                return "small support"
            if p > 5 and p % 3 != 1:
                # p+1 would supply the simple prime 3, already supplied by 5.
                return "residue modulo 3"
            if multiplicity > 1:
                return "square divides a row"
            if p in owners and owners[p] != source:
                return "two distinct owners"
            if p not in owners:
                owners[p] = source
                todo.append((p, p + 1))
    return None


def main():
    src = Path(__file__).with_name("Erdos1052_H2_Finite.lean").read_text()
    match = re.search(r"def survivors : List ℕ :=\s*\[([0-9,\s]+)\]", src)
    candidates = [int(w) for w in match.group(1).split(",")]
    if len(candidates) != len(set(candidates)) or len(candidates) != 125:
        raise ValueError("Unexpected classified list")
    for s in range(3):
        counts = Counter(obstruction(w, s) for w in candidates)
        print(f"v_2(f)={s}: {dict(counts)}")
        if counts[None] != 0:
            raise ValueError("An exponent alternative survived")


if __name__ == "__main__":
    main()
