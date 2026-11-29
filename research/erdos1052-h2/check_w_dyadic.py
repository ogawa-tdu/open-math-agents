"""Exact dyadic obstructions for the finite sets of repeated bases w.

Run with Python 3.9 or later. Uses only integer arithmetic. The input
shortlists and the deduction from a candidate to these row divisors are
documented in WRowDyadic.md. No external service is used at run time.
"""
from functools import lru_cache
from math import gcd, isqrt, prod


REGULAR = {15391, 15619, 16651, 17029, 17839, 18121}
LARGE_CHILD = REGULAR | {16519, 21031, 22531}
SMALL_CHILD = {20809, 21031, 22531, 23011, 24391}
SEVEN = {3, 5, 7, 19, 31, 223, 607}
OWNERS = {5: 19, 7: 223}

# Positive integers encode coprime factors in the residue class 2 mod 3.
# Tuples are prime chains ending at a gap or an occupied prime.
V3 = {
    15391: (17,), 15619: 32042753, 16519: (17,), 16651: (113,),
    17029: (17,), 17839: (17,), 18121: (97,), 21031: (97,),
    22531: (17,), 20809: (257,), 23011: (17,), 24391: 505409,
}
LARGE_PRIME = 2788142024302585555724262358081
WHOLE_PRIME = (23011**16 + 1) // 2
V4 = {
    15391: 93281, 15619: (193,), 16519: 9857,
    16651: 2283551496024737, 17029: 45569, 17839: (LARGE_PRIME, 7),
    18121: (2108929, 5), 21031: (59548897, 389), 22531: 859841,
    20809: (97,), 23011: (WHOLE_PRIME, 157), 24391: 12276929879873,
}
V5 = {
    15391: 5821144660004417, 15619: (19777, 11),
    16651: 3137, 17029: (257,),
    17839: 125337857450329003278177820626914710105600605932583550337,
    18121: 3329,
}
V6 = {
    15391: (257,), 15619: (257,), 16651: (938881, 199),
    17029: 4542600901889, 17839: (1153,), 18121: (2689, 269),
}
V7 = {
    15391: (14593, 7297, 41), 15619: (769,), 16651: (257,),
    17029: (769,), 17839: (257,), 18121: (257,),
}

# A factored portion F of p-1 with F*F > p is enough for Pocklington.
AUX_PRIME = 547054927227072258531947
FACTORED_PORTION = {
    LARGE_PRIME: {AUX_PRIME: 1},
    AUX_PRIME: {122207539717: 1, 4886593: 1},
    WHOLE_PRIME: {2: 5, 3: 1, 5: 1, 11: 1, 13: 1, 59: 1, 97: 1,
                  523: 1, 617: 1, 2729413: 1, 227209669510913: 1},
}


def check(ok, message):
    if not ok:
        raise ValueError(message)


@lru_cache(None)
def prime(p):
    if p not in FACTORED_PORTION:
        if p < 3 or p % 2 == 0:
            return p == 2
        return all(p % k for k in range(3, isqrt(p) + 1, 2))

    factors = FACTORED_PORTION[p]
    part = prod(q**e for q, e in factors.items())
    if (p - 1) % part or part**2 <= p:
        return False
    for q, e in factors.items():
        if e < 1 or not prime(q):
            return False
        if not any(pow(a, p - 1, p) == 1
                   and gcd(pow(a, (p - 1) // q, p) - 1, p) == 1
                   for a in range(2, 200)):
            return False
    return True


def check_split(row, d):
    odd_part = row // 2
    check(2 * odd_part == row and gcd(odd_part, 10) == 1, (d, "parity"))
    h, remainder = divmod(odd_part, d)
    check(remainder == 0 and d % 3 == h % 3 == 2 and gcd(d, h) == 1,
          (d, "split"))


def verify(w, s, witness):
    row = w**(2**s) + 1
    if isinstance(witness, int):
        check_split(row, witness)
        return
    source = w
    for p in witness[:-1]:
        check(prime(p) and row % p == 0 and p % 3 == 1 and p not in (3967, w),
              (w, s, "simple prime", p))
        source, row = p, p + 1
    p = witness[-1]
    check(prime(p) and row % p == 0, (w, s, "last prime", p))
    gap = 2 < p < 2224 and p not in SEVEN
    occupied = p in OWNERS and source != OWNERS[p]
    check(gap or occupied, (w, s, "no obstruction", p))


def main():
    for s, table in [(3, V3), (4, V4), (5, V5), (6, V6), (7, V7)]:
        required = LARGE_CHILD | SMALL_CHILD if s <= 4 else REGULAR
        check(set(table) == required, ("coverage", s))
        for w, witness in table.items():
            verify(w, s, witness)
        print(f"v2(f)={s}: {len(table)} exact obstructions verified")


if __name__ == "__main__":
    main()
