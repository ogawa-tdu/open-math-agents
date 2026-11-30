"""Exact finite checks for the H2 window and the two-path remainder lemma."""
from collections import Counter
from fractions import Fraction as Q
from math import comb, gcd, isqrt, prod


def prime(n):
    return n >= 2 and all(n % t for t in range(2, isqrt(n) + 1))


def check_window():
    # Independent ascending sieve, allowing each unspent simple prime once.
    compulsory = {3, 5, 7, 19, 31, 223, 607}
    spent = {3, 5, 7, 19, 31}
    possible = set(compulsory)
    for p in range(153, 15000, 2):
        if not prime(p) or p in {3967, 433, 991, 1213, 1783}:
            continue
        q = p + 1
        while q % 2 == 0:
            q //= 2
        while q % 3967 == 0:
            q //= 3967
        for r in sorted(possible - spent):
            if q % r == 0:
                q //= r
        if q == 1:
            possible.add(p)
    assert possible == compulsory | {7933, 8191}
    assert not prime(2 * 7933 - 1) and not prime(4 * 7933 - 1)
    cutoff = 2**23
    small = sum(comb(h + 3, 3) * (24 - 11*h) for h in range(3))
    tail = Q(9, 4) * (Q(small, cutoff) + Q(20, 2**33) / (1 - Q(2, 2**11)))
    core = prod(Q(p+1, p) for p in compulsory)
    row_bound = Q(1, 2**16) + Q(1, 3967**3) + Q(3, 7756**2)
    cover = max(Q(1, 7933)+Q(2, 63462)+Q(2, 8190), Q(2, 8190)+Q(2, 14999))
    margin = 1 - core/2 - tail - row_bound - cover
    assert margin > Q(6, 10**6)
    return margin


def check_integer_model():
    core = Q(8388608, 4196191)
    target = 7934 * 8192 * core / 2
    radicand = 7932**2 + 1
    assert 8190**2 * radicand < target**2 < 8191**2 * radicand
    assert 15864**2 < 4 * radicand < 15865**2
    assert core * 7934 * 8192 / target == 2
    assert 15865 == 5 * 3173


def smooth_part(n):
    part = 1
    for p in (2, 3):
        while n % p == 0:
            n //= p
            part *= p
    return part


def check_returns():
    visited = repeated = 0

    def walk(first, p, k, d, start_d, multiplicities, multiplier, depth):
        nonlocal visited, repeated
        visited += 1
        repeated += multiplicities[d] > 1
        assert max(multiplicities.values()) <= first
        assert multiplier * start_d <= d * comb(2*k, k)**first
        if depth == 7:
            return
        for c in range(2, 2*k//d + 1, 2):
            e = c*d - k
            if e <= 0 or gcd(e, 6) != 1 or smooth_part(c) != c:
                continue
            if prime(c*p-1):
                assert smooth_part(e+k) == c and (e+k)//c == d
                multiplicities[e] += 1
                walk(first, c*p-1, k, e, start_d, multiplicities, multiplier*c, depth+1)
                multiplicities[e] -= 1

    for k in range(1, 61):
        if gcd(k, 6) != 1:
            continue
        for p in (5, 7, 11, 13, 17, 19, 23):
            for d in range(1, k+1):
                if gcd(d, 6) == 1:
                    walk(p, p, k, d, d, Counter([d]), 1, 0)
    assert repeated > 0
    return visited, repeated


if __name__ == "__main__":
    check_integer_model()
    gap = check_window()
    print(f"Window gap in millionths, rounded down: {(10**6*gap).__floor__()}")
    states, returns = check_returns()
    print(f"{states} prime-path prefixes, {returns} ending in a repeated state")
