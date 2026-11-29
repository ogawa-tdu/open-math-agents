"""Exact integer reproduction of the three exclusions and the 125-row regression."""
from fractions import Fraction
from functools import lru_cache
from math import isqrt

SCALE = 10**9
MULTIPLIERS = (2, 8, 32, 128, 512, 2048, 446, 1784, 1214)
PATH_DIVISORS = (5, 7, 11, 13, 17, 47, 89, 181, 211, 233)


def prime(n):
    return n >= 2 and all(n % t for t in range(2, isqrt(n) + 1))


ROOT_DIVISORS = tuple(n for n in range(5, 252) if prime(n))


def up(x, y):
    return (x + y - 1) // y


@lru_cache(None)
def cap(depth, r, refined):
    if depth == 0 or r > 3_000_000:
        return up(2 * SCALE, r - 1)
    children = [up(2 * SCALE, 4446 * r - 2)]
    for k in MULTIPLIERS:
        p = k * r - 1
        if p < 2223 or (r in (223, 607) and k % r == 0):
            continue
        if refined and p in (528601, 135319423):
            continue
        if all(p % d for d in PATH_DIVISORS):
            children.append(cap(depth - 1, p, refined))
    return up(SCALE, r) + max(children)


def charges(w, refined):
    terms = []
    for k in range(1, 12, 2):
        q = 2**k * w - 1
        keep = q >= 2223 and all(q % d for d in ROOT_DIVISORS)
        keep = keep and not (refined and q == 528607)
        terms.append(cap(3, q, refined) if keep else 0)
    terms.append(up(3 * SCALE, 2048 * w))
    return terms


def old_classifier_accepts(w, costs):
    seed = min(Fraction(21, 10**6), Fraction(1633, 9 * 4160448) - Fraction(2, 3 * (w - 1)))
    return Fraction(sum(costs), SCALE) + seed > Fraction(4422, 10**8)


def ordinary_cost(u, refined):
    total = up(3 * SCALE, 2**23 * u)
    for k in range(1, 24, 2):
        q = 2**k * u - 1
        if q >= 2223 and all(q % d for d in PATH_DIVISORS):
            if not (refined and q in (528601, 135319423)):
                total += cap(3, q, refined)
    return total


if __name__ == "__main__":
    assert 528601 == 569 * 929 and 528607 == 331 * 1597 and 135319423 == 29 * 4666187
    before = charges(16519, False)
    after = charges(16519, True)
    assert before == [31231, 15136, 1896, 0, 237, 60, 89]
    assert after == [31218, 12298, 0, 0, 237, 60, 89]
    gap = Fraction(4422, 10**8) - Fraction(sum(after), SCALE) - Fraction(2, 3 * (2097153 - 1))
    assert gap == Fraction(667, 6144000000000) and gap > 0
    print(f"W=16519 charges: {before} -> {after}; gap = {gap}")
    for refined in (False, True):
        basic = [ordinary_cost(u, refined) for u in (1, 3967, 19867)]
        special = sum(cap(3, r, refined) - up(SCALE, r) for r in (223, 607))
        assert basic[:2] == [194563, 150465] and special + sum(basic) == 430293
    official = []
    changed = []
    count = 0
    for w in range(15292, 57600):
        if w % 3 != 1 or not prime(w) or not prime(2*w-1):
            continue
        count += 1
        old = charges(w, False)
        new = charges(w, True)
        if old != new:
            changed.append(w)
        assert old_classifier_accepts(w, old) == old_classifier_accepts(w, new)
        if old_classifier_accepts(w, new):
            official.append(w)
    assert count == 505 and len(official) == 125 and changed == [16519]
    print(f"Changes to candidate charges: {changed}; same 125 accepted out of 505.")
