"""Exclude the five even chain labels in all 49 positive split leaf shapes."""
from collections import Counter
from math import isqrt, lcm


R = 3967
BASES = (15391, 15619, 16651, 17029, 17839, 18121)
WITNESSES = (7, 11, 31, 113)


def state_period(p):
    # The initial binary exponent is at least 16-7=9.
    start = state = pow(2, 9, p - 1)
    seen = set()
    while state not in seen:
        seen.add(state)
        state = (2 * state) % (p - 1)
    if state != start:
        raise ArithmeticError("The starting state has a preperiod")
    return len(seen)


def residues(b, s, m, t, k, p):
    level = 7 if b == R else 5
    unit = pow(2, t - level, p - 1)
    a = (unit * 2**level) % (p - 1)
    i = (m * s * unit) % (p - 1)
    z = (pow(2, a, p) + 1) % p
    if not z:
        raise ArithmeticError("Unexpected zero seed residue")
    leaf = (2 * pow(b, i, p) * pow(z, k, p) - 1) % p
    seed = (pow(z, s*a, p) + 1) * pow(2, -1, p) % p
    return leaf, (seed + leaf) % p


def shapes():
    for w in BASES:
        for s, ms in ((1, (2, 4, 6, 8, 10)), (2, (2, 4)), (4, (2,))):
            for m in ms:
                yield R, w, s, m
    yield 15391, R, 1, 2


def main():
    primes = (R, *BASES, *WITNESSES)
    if not all(all(p % j for j in range(2, isqrt(p) + 1)) for p in primes):
        raise ArithmeticError("Composite modulus")
    periods = {p: state_period(p) for p in primes}
    cases = 0
    rejected = Counter()
    for b, c, s, m in shapes():
        # 12 is also the period for the earlier 5040 grid; it is a multiple
        # of all four witness periods and keeps the comparison reproducible.
        period = lcm(12, periods[c], *(periods[p] for p in WITNESSES))
        for k in (2, 4, 6, 8, 10):
            cases += 1
            for t in range(16, 16 + period):
                if residues(b, s, m, t, k, c)[1]:
                    continue
                for p in WITNESSES:
                    leaf, opposite = residues(b, s, m, t, k, p)
                    if not leaf or not opposite:
                        rejected[p] += 1
                        print(b, c, s, m, k, t % period, period, p,
                              "leaf" if not leaf else "opposite shift")
                        break
                else:
                    raise ArithmeticError(("survivor", b, c, s, m, k, t))
    if cases != 245 or rejected != {7: 9, 11: 2, 31: 1, 113: 1}:
        raise ArithmeticError((cases, rejected))
    print(f"{cases} shape-label pairs; {sum(rejected.values())} residue classes rejected")


if __name__ == "__main__":
    main()
