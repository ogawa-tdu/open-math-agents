"""Verify the absence of small positive labels on 49 split direct-leaf shapes.

The parameter triples and opposite-base divisibility are hypotheses from
TwoRootAllocation.md. All modular arithmetic here uses exact integers.
"""

from math import lcm


R = 3967
W_VALUES = (15391, 15619, 16651, 17029, 17839, 18121)
BLOCKED = (7, 31, 73, 113)


def orbit_period(p):
    """Eventual period of 2^t modulo p-1, after its two-part is killed."""
    odd = p - 1
    while odd % 2 == 0:
        odd //= 2
    if odd == 1:
        return 1
    r = 2 % odd
    order = 1
    while r != 1:
        r = 2 * r % odd
        order += 1
    return order


def shapes():
    for w in W_VALUES:
        for s, choices in ((1, (2, 4, 6, 8, 10)), (2, (2, 4)), (4, (2,))):
            for m in choices:
                yield R, w, s, m
    yield 15391, R, 1, 2


def leaf_data(t, b, s, m, p):
    """z, 2*b^i and (z^g+1)/2 modulo p."""
    h = 7 if b == R else 5
    a = pow(2, t, p - 1)
    i = m * s * pow(2, t - h, p - 1)
    z = (1 + pow(2, a, p)) % p
    if z == 0:
        return None
    n = (pow(z, s * a, p) + 1) * pow(2, -1, p) % p
    return z, 2 * pow(b, i, p) % p, n


def check():
    tested = list(shapes())
    if len(tested) != 49:
        raise ArithmeticError("Unexpected number of direct-leaf shapes")
    counts = {}
    for k in range(2, 17, 2):
        remaining = []
        for b, c, s, m in tested:
            primes = (c, *BLOCKED)
            h = 7 if b == R else 5
            if any((p-1) % (1 << (17-h)) == 0 for p in primes):
                raise ArithmeticError("Period may start after t=16")
            period = lcm(*(orbit_period(p) for p in primes))
            for t in range(16, 16+period):
                for p in primes:
                    data = leaf_data(t, b, s, m, p)
                    if data is None:
                        break
                    z, coefficient, n = data
                    leaf = (coefficient * pow(z, k, p) - 1) % p
                    if leaf == 0:
                        break
                    if (leaf+n) % p == 0:
                        if p != c:
                            break
                    elif p == c:
                        break
                else:
                    remaining.append((b, c, s, m, t, period))
        counts[k] = remaining
    if any(counts[k] for k in (2, 4, 6, 8, 10, 12)):
        raise ArithmeticError("A claimed small-label exclusion failed")
    print("49 shapes, all t >= 16: no even label from 2 through 12.")
    for k in (14, 16):
        print("At k =", k, "the four-prime screen leaves", counts[k])


if __name__ == "__main__":
    check()
