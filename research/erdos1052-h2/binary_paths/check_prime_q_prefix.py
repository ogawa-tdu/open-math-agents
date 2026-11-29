"""Check the abundance brackets for 19 low supports in the 22531 branch.

The JSON specifies one prefix through 4*10**9 and a simultaneously admissible
finite extension for each support through 7*10**7. This does not assert the
existence of a unitary-perfect completion. All checks use exact integers.
"""
from collections import Counter
from fractions import Fraction
from functools import cache
import json
from math import isqrt, prod
from pathlib import Path


@cache
def prime(n):
    if n < 3 or n % 2 == 0:
        return n == 2
    return all(n % divisor for divisor in range(3, isqrt(n)+1, 2))


def require(condition):
    if not condition:
        raise ArithmeticError("invalid finite witness")


def check(record):
    prefix = record["support"]
    added = record["added"]
    all_simple = sorted(prefix + added)
    repeated = (3967, 22531, 65537)
    small = {3, 5, 7, 19, 31, 223, 607}
    require(len(all_simple) == len(set(all_simple)))
    require(all(p <= 4*10**9 for p in prefix))
    require(len(added) >= 2 and all(4*10**9 < p <= 10**12 for p in added))
    require(small <= set(prefix) and set(all_simple).isdisjoint(repeated))
    require(all(p % 2 == 1 and prime(p) and
                (p in small or (p >= 2224 and p % 3 == 1)) for p in all_simple))
    consumed = {31}  # occupied by 3967^e+1 for every odd e
    for p in all_simple:
        rest = p + 1
        for factor in (2, *repeated):
            while rest % factor == 0:
                rest //= factor
        for child in prefix:
            if rest % child == 0:
                require(child not in consumed)
                consumed.add(child)
                rest //= child
        require(rest == 1)
    value = prod(Fraction(p+1,p) for p in prefix)
    require(all(value*(p+1) < 2*p for p in added))
    require(value*prod(Fraction(p+1,p) for p in added) > 2)
    return frozenset(p for p in prefix if p <= 70_000_000)


if __name__ == "__main__":
    records = json.loads(Path(__file__).with_name("prime_q_prefix_witnesses.json").read_text())
    require(len({check(record) for record in records}) == len(records) == 19)
    counts = Counter(len(record["added"]) for record in records)
    require(counts == {2: 16, 3: 2, 5: 1})
    print("19 distinct support brackets verified:", dict(sorted(counts.items())))
