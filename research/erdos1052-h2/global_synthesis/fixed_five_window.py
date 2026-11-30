"""Exact finite comparisons for exterior supplies five through seven at seed 65537."""
from fractions import Fraction
from itertools import product
from math import isqrt, prod

SEED = 65537
LIMIT = 2**21
INSIDE = (3, 5, 19, 607, 19423, 7, 223)
POSSIBLE = (126943, 131071, 155383, 262147, 524287, 1048573, 1769281, 2031103)


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))


def gain(primes):
    return prod((Fraction(p + 1, p) for p in primes), start=Fraction(1))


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


GROUPS = ((3, 5, 19, 607, 19423), (7, 223), (8191, 16381), (7933, 63463))
BASES = (20809, 21031, 22531, 23011, 24391)
LARGE_LIMIT = 2**24
LARGE_WINDOW = (*POSSIBLE, 4194271, 6365311, 7077127, 8662657,
                12730621, 14154247, 16248703, 16248823, 16777183)


def surviving_ledgers(h):
    denominator = SEED**h
    full = (31, *(p for group in GROUPS for p in group))
    slack = 2 / gain(full)
    windows = []
    for flags in product((False, True), repeat=len(GROUPS)):
        inside = tuple(p for flag, group in zip(flags, GROUPS) if flag for p in group)
        low = gain(inside)
        binary_cost = 1 + sum(((p + 1) & -(p + 1)).bit_length() - 1 for p in inside)
        windows.append((flags, low, slack * low, binary_cost))
    result = set()
    for w in BASES:
        i, r_power = 0, 1
        while r_power <= 2 * denominator:
            j, odd = 0, r_power
            while odd <= 2 * denominator:
                for flags, low, high, cost in windows:
                    # All integer powers in the original broad interval are tested.
                    for b in range(cost, (2 * denominator // odd).bit_length()):
                        numerator = odd << b
                        if (low.numerator * denominator <= low.denominator * numerator
                                and high.denominator * numerator <= high.numerator * denominator):
                            result.add((b, i, j, w if j else 0, flags))
                j += 1
                odd *= w
            i += 1
            r_power *= 3967
    return result


def verify_family():
    targets = []
    for h in range(5, 8):
        b = 16 * h - 11
        expected = {(b, 1, 0, 0, (True, True, False, False))}
        if h == 7:
            expected.add((29, 1, 5, 21031, (True, False, False, True)))
        if surviving_ledgers(h) != expected:
            raise ValueError(f"Unexpected surviving ledger at exterior supply {h}")
        targets.append(Fraction(2**b * 3967, SEED**h) / gain(INSIDE))
    if not 1 < min(targets) <= max(targets) < Fraction(14292, 14291):
        raise ValueError("Common lower cutoff failed")
    if not LARGE_LIMIT // 2 < 223**3:
        raise ValueError("Too many odd factors for the enlarged window")
    allowed = (1, 223, 3967, 19423, SEED, *LARGE_WINDOW)
    found = {
        p
        for b in range(1, 25)
        for x in allowed
        for y in allowed
        if 14291 < (p := 2**b * x * y - 1) <= LARGE_LIMIT and prime(p)
    }
    if found != set(LARGE_WINDOW):
        raise ValueError(f"Unexpected enlarged window {sorted(found)}")
    upper = (1 + Fraction(1, SEED**2)) * gain(LARGE_WINDOW) * (1 + Fraction(1, LARGE_LIMIT))**101
    if not upper < min(targets):
        raise ValueError("The common upper bound fails")
    return targets, upper


def verify_second_ledger():
    used = GROUPS[0] + GROUPS[3]
    remaining = 29 - 1 - sum(((p + 1) & -(p + 1)).bit_length() - 1 for p in used)
    target = Fraction(2**29 * 3967 * 21031**5, SEED**7) / gain(used)
    if remaining != 9 or not 1 < target < Fraction(14202, 14201):
        raise ValueError("Second ledger cutoffs failed")
    small = (42061, 84121, 126943, 155383, 168247, 262147, 672967, 1345933, 1345951, 2031103)
    allowed = (1, 3967, 19423, 21031, 63463, SEED, *small)
    if not LIMIT // 2 < 3967**2:
        raise ValueError("Second ledger odd-factor count exceeded")
    found = {
        p for b in range(1, remaining + 1) for x in allowed
        if 14201 < (p := 2**b * x - 1) <= LIMIT and prime(p)
    }
    upper = (1 + Fraction(1, SEED**2)) * gain(small) * (1 + Fraction(1, LIMIT))**remaining
    if found != set(small) or not upper < target:
        raise ValueError("Second ledger was not excluded")
    return target, upper


if __name__ == "__main__":
    target, upper = verify()
    print("Possible additional inside primes at or below", LIMIT, "=", list(POSSIBLE))
    print(f"Required {float(target):.12f}, upper bound {float(upper):.12f}")
    targets, upper = verify_family()
    print("Supplies 5, 6, 7 require", [f"{float(x):.12f}" for x in targets])
    print(f"Common upper bound {float(upper):.12f} using {len(LARGE_WINDOW)} possible small primes")
    target, upper = verify_second_ledger()
    print(f"Second ledger at seven requires {float(target):.12f}, upper bound {float(upper):.12f}")
