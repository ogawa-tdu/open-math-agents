"""Quadratic-order certificates for the two explicit fixed-layer primes."""

from math import factorial, gcd


def root_power(exponent, modulus, trace=5):
    """Compute T**exponent in (Z/modulus)[T]/(T*T - trace*T + 1)."""
    def multiply(left, right):
        a, b = left
        c, d = right
        return ((a*c - b*d) % modulus, (a*d + b*c + trace*b*d) % modulus)

    result = (1, 0)
    base = (0, 1)
    while exponent:
        if exponent % 2:
            result = multiply(result, base)
        base = multiply(base, base)
        exponent //= 2
    return result


def verify_prime(n, trace):
    """Certify n using the 65537-primary part of the quadratic element's order."""
    z = 65537
    h = 128
    assert (n + 1) % z**h == 0 and (n + 1) % z**(h+1) != 0
    assert gcd(trace**2 - 4, n) == 1
    assert root_power(n + 1, n, trace) == (1, 0)
    a, b = root_power((n + 1) // z, n, trace)
    assert gcd(n, gcd(a - 1, b)) == 1
    assert (z**h - 1)**2 > n


if __name__ == "__main__":
    z = 65537
    leaf = 2*z**128 - 1
    verify_prime(leaf, 5)
    print(f"Verified internal leaf prime ({leaf.bit_length()} bits).")

    cofactor = 2 * 3967**12 * 22531**24 * (2**107 - 1) * (2**127 - 1)
    p = cofactor*z**128 - 1
    verify_prime(p, 3)
    d, remainder = divmod(p - 1, 192)
    assert remainder == 0 and d > 1 and gcd(d, factorial(96)) == 1
    assert pow(65536, d, p) == p - 1
    print(f"Verified binary root prime ({p.bit_length()} bits) and multiplier.")
