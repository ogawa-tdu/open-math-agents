"""Check the period-660 Gaussian-quartic filter for the direct 3968 terminal."""

from collections import Counter
from math import isqrt

R = 3967
PERIOD = 660
FIRST = 20
ONE = (1, 0)
MINUS_ONE = (R - 1, 0)
I = (0, 1)
MINUS_I = (0, R - 1)


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def times(x, y):
    a, b = x
    c, d = y
    return (a * c - b * d) % R, (a * d + b * c) % R


def power(x, exponent):
    value = ONE
    while exponent:
        if exponent & 1:
            value = times(value, x)
        x = times(x, x)
        exponent //= 2
    return value


def gaussian_character(u):
    """Direct exponentiation in F_R[i] and a conjugate-quotient check."""
    result = power((1, u), (R * R - 1) // 4)
    inverse_norm = pow(1 + u * u, -1, R)
    quotient = ((1 - u * u) * inverse_norm % R, -2 * u * inverse_norm % R)
    require(result == power(quotient, (R + 1) // 4), "Frobenius quotient mismatch")
    require(result in (ONE, MINUS_ONE, I, MINUS_I), "not a fourth root of one")
    return result


def residue(t):
    return pow(2, pow(2, t - 1, R - 1), R)


def main():
    require(all(R % m for m in range(2, isqrt(R) + 1)), "R must be prime")
    require(R % 4 == 3 and R - 1 == 2 * 1983, "wrong modulus")
    require(pow(2, PERIOD, 1983) == 1, "period witness failed")

    # Check the comparison with the ordinary rational quartic character at the
    # three small prime seeds where 1+i*U is primary and U^2+1 fits in memory.
    for t in (2, 3, 4):
        U = 1 << (1 << (t - 1))
        z = U * U + 1
        x, y = gaussian_character(U % R)
        decode = {ONE: 1, MINUS_ONE: -1, I: U, MINUS_I: -U}
        require(pow(R, (z - 1) // 4, z) == decode[x, y] % z,
                "ordinary quartic character comparison failed")

    counts = Counter()
    survivors = []
    u = residue(FIRST)
    for t in range(FIRST, FIRST + PERIOD):
        require(u == residue(t) == residue(t + PERIOD), "index reduction mismatch")
        char = gaussian_character(u)
        counts[char] += 1
        if char == MINUS_ONE:
            survivors.append(t % PERIOD)
        u = u * u % R
    require(u == residue(FIRST), "squaring orbit did not close")
    require(counts == {ONE: 166, MINUS_ONE: 158, I: 164, MINUS_I: 172},
            "unexpected character distribution")
    require(len(set(survivors)) == 158, "unexpected number of surviving classes")
    print("period=660  +1=166  -1=158  +i=164  -i=172")
    print("excluded=502  surviving=158")
    print("surviving t mod 660:", *sorted(survivors))


if __name__ == "__main__":
    main()
