"""One binary primitive-prime chain forbidden by the double use of 5."""
from math import gcd, isqrt


def check():
    m = 54361
    a = 16*m
    p, u, v = 10437313, 5218657, 2609329
    for n in (m, p, u, v):
        if n < 2 or any(n % d == 0 for d in range(2, isqrt(n)+1)):
            raise ArithmeticError(("composite", n))
    if (p+1, u+1) != (2*u, 2*v) or any(n % 3 != 1 for n in (p, u, v)):
        raise ArithmeticError("incorrect shift or residue")
    if pow(2, a, p) != p-1 or pow(2, 32, p) != 5231653:
        raise ArithmeticError("incorrect order")
    if gcd(pow(2, a, u)+1, u) != 1 or (p-1) != 12*a or (v+1) % 5:
        raise ArithmeticError("incorrect gcd, multiplier or last divisor")
    print("m = 54361: three simple primes force a second shifted factor at 5")


if __name__ == "__main__":
    check()
