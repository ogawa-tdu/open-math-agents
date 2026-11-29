"""Check the divisor identities on short dyadic rows using exact integers.

The sample concerns the general number-theoretic lemma. It neither tests the
H2 candidate assumptions nor enumerates all divisors of all dyadic rows.
"""

from collections import Counter
from math import gcd, isqrt


def prime(p):
    return p >= 2 and all(p % q for q in range(2, isqrt(p) + 1))


def require(condition):
    if not condition:
        raise ValueError("divisor carry check failed")


def check_divisor(z, g, n, u, sign):
    require(u > 1 and n % u == 0 and (u - sign) % z == 0)
    value = u - sign
    k = 0
    while value % z == 0:
        k += 1
        value //= z
    x = z**k
    v = n // u
    a = value
    b, rem = divmod(2 * v - sign, x)
    require(rem == 0 and a >= 2 and b >= 3 and gcd(a, b) == 1)
    c, rem = divmod(a + b, x)
    require(rem == 0 and a * b + sign * c == z ** (g - 2 * k))
    f = min(a, b)
    carry, rem = divmod(f * f - sign * c, x)
    require(rem == 0 and carry != 0 and c * f - carry == z ** (g - 3 * k))
    y = z ** (g - 3 * k)
    high = carry * carry - sign * c**3
    require(high == c * c * x * carry - y * y - 2 * y * carry)
    require(high != 0 and high % min(x, y) == 0)
    require(7 * k < 2 * g)
    if z > 4096:
        require(11 * k < 3 * g)
    return k


def main():
    counts = Counter()
    cases = set()
    for z in range(19, 100, 2):
        if not prime(z):
            continue
        for g in (1, 2, 4, 8, 16, 32, 64, 128):
            n = (z**g + 1) // 2
            # Only search small divisors or small complementary divisors with
            # a necessary residue. Both sides of each exact division get tested.
            for sign in (-1, 1):
                residues = {sign % z, sign * ((z + 1) // 2) % z}
                for residue in residues:
                    for divisor in range(residue, min(100000, n) + 1, z):
                        if divisor <= 1 or n % divisor:
                            continue
                        for u in {divisor, n // divisor}:
                            if u > 1 and (u - sign) % z == 0:
                                key = (z, g, u, sign)
                                if key not in cases:
                                    cases.add(key)
                                    k = check_divisor(z, g, n, u, sign)
                                    counts[sign, k] += 1
    for example in [(67, 4, 937, -1), (19, 64, 87553, 1)]:
        require(example in cases)
    print("Distinct signed divisors checked:", len(cases))
    for (sign, k), count in sorted(counts.items()):
        print(f"sign={sign:+d}, valuation={k}: {count}")
    z, g, v = 5689, 16, 76801
    n = (z**g + 1) // 2
    require(prime(z) and n % v == 0)
    require(check_divisor(z, g, n, n // v, -1) == 1)
    z, g = 37, 32
    u = 449 * 577 * 2424833
    n = (z**g + 1) // 2
    require(u == 628208759809 and check_divisor(z, g, n, u, -1) == 2)
    print("Verified the z=5689 complementary divisor and a z=37 divisor of valuation 2.")


if __name__ == "__main__":
    main()
