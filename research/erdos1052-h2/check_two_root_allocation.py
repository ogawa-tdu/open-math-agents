"""Exact shortlists and orbit obstructions for a direct leaf with no seed label.

Run with Python 3.8+. All checks take place in integer or modular arithmetic;
the proof that the tested cases exhaust the mathematical hypotheses is in
TwoRootAllocation.md. Here the two roots are prime divisors of a seed row.
"""

from math import isqrt


R = 3967
BASES = (15391, 15619, 16651, 17029, 17839, 18121)
MAX_M_TIMES_S = {3967: 10, 15391: 2, 15619: 0, 16651: 0,
                 17029: 0, 17839: 1, 18121: 0}
NONFLAT_FROM_S = {3967: 32, 15391: 8, 15619: 1, 16651: 1,
                  17029: 1, 17839: 4, 18121: 2}
# w, leaf base b, s=g/a, m=i*2^L/g, orbit period, t mod period:
# small prime and whether it divides the leaf or the opposite shift.
WITNESSES = {
    (15391, 15391, 1, 2, 660, 172): (31, "leaf"),
    (17839, 3967, 1, 3, 990, 910): (7, "opposite"),
    (17839, 3967, 1, 10, 990, 240): (7, "leaf"),
    (17839, 3967, 2, 2, 990, 222): (7, "leaf"),
    (17839, 17839, 1, 1, 660, 122): (7, "leaf"),
}


def check(test, label):
    if not test:
        raise ValueError(label)


def is_prime(p):
    return p >= 2 and all(p % j for j in range(2, isqrt(p) + 1))


def dyadic_shift(b):
    v = b * b - 1
    return (v & -v).bit_length() - 2


def initial_state(b, p, s, m, t):
    """x=2^a mod p, y=b^i mod p, e=g mod (p-1)."""
    ell = dyadic_shift(b)
    check(t >= ell, "small initial index")
    return pow(2, 2**t, p), pow(b, m * s * 2**(t-ell), p), s * 2**t % (p-1)


def next_state(state, p):
    x, y, e = state
    return x*x % p, y*y % p, 2*e % (p-1)


def double_opposite_numerator(state, p):
    x, y, e = state
    z = (x + 1) % p
    # Actual g is positive even when its reduced exponent e vanishes.
    seed_power = pow(z, e, p) if z else 0
    return (seed_power + 4*y - 1) % p


def cross_orbit(b, c, s, m):
    initial = initial_state(b, c, s, m, 16)
    state = initial
    seen = set()
    hits = []
    while state not in seen:
        t = 16 + len(seen)
        seen.add(state)
        if (state[0] + 1) % c and double_opposite_numerator(state, c) == 0:
            hits.append(t)
        state = next_state(state, c)
    check(state == initial, "nonzero preperiod")
    return len(seen), [t % len(seen) for t in hits]


def check_witness(b, s, m, period, residue, p, target):
    check(is_prime(p) and p < b and p != R, "invalid witness prime")
    first = residue
    while first < 16:
        first += period
    initial = initial_state(b, p, s, m, first)
    state = initial
    for _ in range(period):
        state = next_state(state, p)
    check(state == initial, "witness does not persist")
    if target == "leaf":
        check((2*initial[1] - 1) % p == 0, "false leaf obstruction")
    else:
        check(target == "opposite" and p == 7, "invalid opposite owner")
        check(double_opposite_numerator(initial, p) == 0, "false opposite obstruction")


def main():
    for b, maximum in MAX_M_TIMES_S.items():
        ell = dyadic_shift(b)
        check(is_prime(b) and 0 < ell < 16, "base and binary shift")
        # M log2(b) < (65/64)*2^ell. Verify the exact integer cutoff.
        check(b**(64*(maximum+1)) >= 2**(65*2**ell), "insufficient cutoff")
        check(b**(64*maximum) < 2**(65*2**ell), "nonmaximal cutoff")
        threshold = NONFLAT_FROM_S[b]
        check(b**threshold >= 2**(2**(ell+1)), "invalid flat-subtree threshold")
        check(b**(threshold//2) < 2**(2**(ell+1)), "nonminimal threshold")
    count = 0
    actual = set()
    for w in BASES:
        for b, c in ((R, w), (w, R)):
            s = 1
            while s <= MAX_M_TIMES_S[b]:
                for m in range(1, MAX_M_TIMES_S[b] // s + 1):
                    count += 1
                    period, hits = cross_orbit(b, c, s, m)
                    actual.update((w, b, s, m, period, t) for t in hits)
                s *= 2
    check(count == 112 and actual == set(WITNESSES), "cross-orbit coverage")
    for key, (p, target) in WITNESSES.items():
        w, b, s, m, period, residue = key
        check_witness(b, s, m, period, residue, p, target)
        print(f"w={w}, b={b}, s={s}, m={m}, t={residue} mod {period}: {target}, p={p}")
    print(f"{count} tuples checked; {len(actual)} surviving residue classes rejected")


if __name__ == "__main__":
    main()
