"""Verify the quadratic-order certificate in supplier_groups.md for h = 128."""

from math import gcd


def root_power(exponent, modulus):
    """Power of T represented in the basis (1, T), with T*T = 5*T - 1."""
    def multiply(left, right):
        a, b = left
        c, d = right
        return ((a*c - b*d) % modulus, (a*d + b*c + 5*b*d) % modulus)

    result = (1, 0)
    base = (0, 1)
    while exponent:
        if exponent % 2:
            result = multiply(result, base)
        base = multiply(base, base)
        exponent //= 2
    return result


if __name__ == "__main__":
    z = 65537
    h = 128
    n = 2*z**h - 1
    assert gcd(21, n) == 1
    assert root_power(n + 1, n) == (1, 0)
    a, b = root_power((n + 1) // z, n)
    assert gcd(n, gcd(a - 1, b)) == 1
    assert (z**h - 1)**2 > n
    print(f"Verified certificate for 2*{z}^{h}-1 ({n.bit_length()} bits).")
