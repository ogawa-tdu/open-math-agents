"""Quadratic-character obstructions for two distinct direct defect roots, g=a."""

from math import isqrt, lcm


R = 3967
BASES = (15391, 15619, 16651, 17029, 17839, 18121)


def prime(p):
    return p > 1 and all(p % d for d in range(2, isqrt(p) + 1))


def character(x, p):
    value = pow(x % p, (p - 1) // 2, p)
    if value not in (0, 1, p - 1):
        raise ArithmeticError((p, value))
    return -1 if value == p - 1 else value


def cycle(p):
    # At index t the state is 2**t mod (p-1), sufficient for both exponents.
    start = state = pow(2, 16, p - 1)
    states = []
    seen = set()
    while state not in seen:
        seen.add(state)
        states.append(state)
        state = (2 * state) % (p - 1)
    if state != start:
        raise ArithmeticError("Initial state is not on the cycle")
    return states


def evaluate(p, exponent):
    z = (pow(2, exponent, p) + 1) % p
    if z == 0:
        raise ArithmeticError("A zero seed residue needs a separate branch")
    return character(1 - pow(z, exponent, p), p)


def table():
    if not all(prime(p) for p in (R, *BASES)):
        raise ArithmeticError("Composite modulus in the character table")
    r_values = [evaluate(R, e) for e in cycle(R)]
    if 0 in r_values:
        raise ArithmeticError("Unexpected binary order at 3967")
    rows = []
    for w in BASES:
        w_values = [evaluate(w, e) for e in cycle(w)]
        period = lcm(len(r_values), len(w_values))
        shared = 0
        forced = [0, 0, 0]
        for offset in range(period):
            right = w_values[offset % len(w_values)]
            if right == 0:
                shared += 1
                continue
            # u carries R, v carries w; a square own base cannot change the sign.
            u_child = character(R, w) == 1 and right == -1
            v_child = (character(w, R) == 1
                       and r_values[offset % len(r_values)] == -1)
            forced[int(u_child) + int(v_child)] += 1
        rows.append((w, period, shared, *forced))
    return rows


if __name__ == "__main__":
    print("w, period, shared, neither forced, one forced, both forced")
    for row in table():
        print(*row, sep=", ")
