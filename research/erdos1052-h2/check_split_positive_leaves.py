"""Residue constraints on a positive-donor leaf at a split direct root."""

from functools import cache
from math import gcd, isqrt, lcm


R = 3967
BASES = (15391, 15619, 16651, 17029, 17839, 18121)
MODULUS = 5040


def primes_for_grid():
    allowed_simple = {3, 5, 7, 19, 31, 223, 607, 7933, 8191, 16381, 19423}
    occupied = {3, 5, 7, 19, 31}
    primes = [p for p in range(3, MODULUS + 2, 2)
              if MODULUS % (p - 1) == 0
              and all(p % d for d in range(2, isqrt(p) + 1))]
    if any(p in (R, *BASES) or p in allowed_simple - occupied for p in primes):
        raise ArithmeticError("Grid includes a possible child of the opposite root")
    return primes


SMALL = primes_for_grid()


def binary_order(n):
    odd = n // (n & -n)
    if odd == 1:
        return 1
    return next(j for j in range(1, odd + 1) if pow(2, j, odd) == 1)


def parameters(b, t, s, m, p):
    level = 7 if b == R else 5
    a = pow(2, t, p - 1)
    i = (m * s * pow(2, t - level, p - 1)) % (p - 1)
    z = (1 + pow(2, a, p)) % p
    n = (pow(z, s * a, p) + 1) * pow(2, -1, p) % p
    return z, pow(b, i, p), n


@cache
def small_grid(b, s, m, offset):
    t = 16 + offset
    ks = list(range(0, MODULUS, 2))
    for p in SMALL:
        z, bi, n = parameters(b, t, s, m, p)
        if z == 0 or n == 0:
            return []
        allowed = set()
        power = 1
        for j in range(p - 1):
            u = (2 * bi * power - 1) % p
            if u and (u + n) % p:
                allowed.add(j)
            power = power * z % p
        ks = [k for k in ks if k % (p - 1) in allowed]
    return ks


@cache
def log_setup(z, c):
    order = c - 1
    rest = c - 1
    factors = []
    for f in range(2, isqrt(c - 1) + 1):
        if rest % f == 0:
            factors.append(f)
            while rest % f == 0:
                rest //= f
    if rest > 1:
        factors.append(rest)
    for f in factors:
        while order % f == 0 and pow(z, order // f, c) == 1:
            order //= f
    step = isqrt(order) + 1
    small = {pow(z, e, c): e for e in range(min(step, order))}
    return order, step, pow(z, -step, c), small


def residue_class(z, target, c):
    if not z or not target:
        return None
    order, step, inv, small = log_setup(z, c)
    for block in range(order // step + 1):
        if target in small:
            return (block * step + small[target]) % order, order
        target = target * inv % c
    return None


def screen(b, c, s, m):
    grid_period = binary_order(MODULUS)
    period = lcm(grid_period, binary_order(c - 1))
    survivors = 0
    first = None
    for offset in range(period):
        t = 16 + offset
        z, bi, n = parameters(b, t, s, m, c)
        pair = residue_class(z, (1 - n) * pow(2 * bi, -1, c) % c, c)
        if pair is None:
            continue
        residue, order = pair
        divisor = gcd(MODULUS, order)
        ks = small_grid(b, s, m, offset % grid_period)
        if any((k - residue) % divisor == 0 for k in ks):
            survivors += 1
            if first is None:
                first = t
    return period, survivors, first


def check_18121_leaf():
    b, c, s, m, t = R, 18121, 1, 2, 42
    if screen(b, c, s, m) != (60, 1, t):
        raise ArithmeticError("Unexpected index classes for 18121")
    z, bi, n = parameters(b, t, s, m, c)
    target = (1 - n) * pow(2 * bi, -1, c) % c
    # Replay the discrete log by direct enumeration, independently of log_setup.
    exponent_hits = [k for k in range(c - 1) if pow(z, k, c) == target]
    if exponent_hits != list(range(742, c - 1, 3020)):
        raise ArithmeticError(exponent_hits)
    permitted_grid = set(small_grid(b, s, m, (t-16) % binary_order(MODULUS)))
    residues = [k for k in range(742, lcm(3020, MODULUS), 3020)
                if k % MODULUS in permitted_grid]
    if len(residues) != 24 or {k % 18120 for k in residues} != {3762}:
        raise ArithmeticError(residues)
    print("18121, b=3967, g=a, i=a/64: t=42 (mod 60), k=3762 (mod 18120)")


if __name__ == "__main__":
    print("grid", MODULUS, "period", binary_order(MODULUS), "primes", SMALL)
    for w in BASES:
        for s, ms in ((1, (2, 4, 6, 8, 10)), (2, (2, 4)), (4, (2,))):
            for m in ms:
                print(R, w, s, m, *screen(R, w, s, m), flush=True)
    print(15391, R, 1, 2, *screen(15391, R, 1, 2))
    check_18121_leaf()
