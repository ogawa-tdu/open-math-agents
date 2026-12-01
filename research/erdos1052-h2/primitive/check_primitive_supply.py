"""Verify the finite part of the primitive binary-root estimate. Python 3."""

import json
from fractions import Fraction
from functools import lru_cache
from math import gcd, isqrt, prod
from pathlib import Path


# Inputs from the fixed-pair support classification. These seven primes cover
# all odd prime divisors of n below 2223; each listed collision prime is simple.
SMALL_SUPPORT = {3, 5, 7, 19, 31, 223, 607}
REPEATED_ODD = {3967, 21031, 65537}
SPENT = {5: 19, 7: 223, 19: 607}


def trial_prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def excluded_indices(data):
    @lru_cache(maxsize=None)
    def prime(q):
        if q < 1000:
            return trial_prime(q)
        base, raw_factors = data["lucas"][str(q)]
        factors = {int(p): exponent for p, exponent in raw_factors.items()}
        assert all(2 <= p < q and exponent >= 1 and prime(p)
                   for p, exponent in factors.items())
        assert prod(p ** exponent for p, exponent in factors.items()) == q - 1
        assert pow(base, q - 1, q) == 1
        assert all(gcd(pow(base, (q - 1) // p, q) - 1, q) == 1 for p in factors)
        return True

    excluded = set()
    for key, (kind, q, v) in data["rows"].items():
        index = int(key)
        assert 3 <= index < 2000 and trial_prime(index) and index not in excluded
        excluded.add(index)
        assert q > 1 and pow(2, 16 * index, q) == q - 1
        if kind == "res":
            # An odd divisor 2 mod 3 needs a prime 2 mod 3. Its only
            # possible odd sources here are 5 and 65537, both excluded.
            assert q % 3 == 2 and gcd(q, 2 * 5 * 65537) == 1
            continue
        assert q % 2 and prime(q) and q not in REPEATED_ODD
        if kind == "small":
            assert q < 2223 and q not in SMALL_SUPPORT
        elif kind == "shift":
            assert 2 < v < 2223 and trial_prime(v) and v not in SMALL_SUPPORT
            assert (q + 1) % v == 0
        elif kind == "collision":
            supplier = SPENT[v]
            assert q != supplier and (q + 1) % v == (supplier + 1) % v == 0
        else:
            raise ValueError(f"Unknown witness type {kind}")
    return excluded


def main():
    if not __debug__:
        raise RuntimeError("Run this checker without -O.")
    path = Path(__file__).with_name("primitive_supply_witnesses.json")
    data = json.loads(path.read_text(encoding="utf-8"))
    excluded = excluded_indices(data)
    allowed = [p for p in range(3, 2000, 2) if trial_prime(p) and p not in excluded]
    print(f"Verified {len(excluded)} excluded prime indices and "
          f"{len(data['lucas'])} Lucas certificate entries.")

    for exterior, denominator in [(94, 1108), (104, 1445)]:
        slots = exterior - 1
        assert len(allowed) >= slots
        nonprimitive_cap = sum(Fraction(1, p) for p in allowed[:slots])
        assert nonprimitive_cap < Fraction(1, 8)
        # A nonprimitive group for p occupies one slot and supplies at most
        # a/p. A primitive tree occupies one slot. Under the tested cap it
        # supplies at most a/denominator. Fill the slots with the largest
        # possible contributions; distinct groups use distinct primes.
        larger = [p for p in allowed[:slots] if p < denominator]
        mixed_cap = sum(Fraction(1, p) for p in larger)
        mixed_cap += Fraction(slots - len(larger), denominator)
        assert mixed_cap < Fraction(1, 8)
        print(f"H={exterior}: {slots} slots, largest-only-nonprimitive sum "
              f"{float(nonprimitive_cap):.12f}; {len(larger)} prime slots "
              f"and {slots - len(larger)} slots at 1/{denominator} give "
              f"{float(mixed_cap):.12f} < 1/8 (comparison exact).")


if __name__ == "__main__":
    main()
