"""Exact finite comparisons for the exterior-five forest on the 65537 layer."""
from fractions import Fraction
from math import isqrt, prod

SEED = 65537
LIMIT = 2**21
INSIDE = (3, 5, 19, 607, 19423, 7, 223)
POSSIBLE = (126943, 131071, 155383, 262147, 524287, 1048573, 1769281, 2031103)


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def gain(primes):
    return prod(Fraction(p + 1, p) for p in primes)


def verify():
    target = Fraction(2**69 * 3967, SEED**5) / gain(INSIDE)
    if not 1 < target < Fraction(14292, 14291):
        raise ValueError("Lower cutoff for additional inside primes failed")

    # At most two odd factors, counted with multiplicity, fit in (p+1)/2.
    if not LIMIT // 2 < 223**3:
        raise ValueError("Odd factor count exceeded")
    allowed = (1, 223, 3967, 19423, SEED, *POSSIBLE)
    window = {
        p
        for b in range(1, 22)
        for x in allowed
        for y in allowed
        if 14291 < (p := 2**b * x * y - 1) <= LIMIT and prime(p)
    }
    if window != set(POSSIBLE):
        raise ValueError(f"Unexpected finite window {sorted(window)}")

    upper = (1 + Fraction(1, SEED**2)) * gain(POSSIBLE) * (1 + Fraction(1, LIMIT))**69
    if not upper < target:
        raise ValueError("The tail comparison does not exclude exterior supply five")
    return target, upper


if __name__ == "__main__":
    target, upper = verify()
    print("Possible additional inside primes at or below", LIMIT, "=", list(POSSIBLE))
    print(f"Required {float(target):.12f}, upper bound {float(upper):.12f}")
