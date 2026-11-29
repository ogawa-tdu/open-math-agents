"""Check the signed remainder and the order-eight congruences on local data."""

from collections import Counter


def require(condition):
    if not condition:
        raise ArithmeticError("split leaf arithmetic check failed")


def signed_remainder(z, g, p, k):
    c, rem = divmod(p + 1, z**k)
    require(rem == 0 and c >= 2 and pow(z, g, p) == p - 1)
    q, r = divmod(g, k)
    require((c**q + z**r) % p == 0 and c**q > z**k)


def order_eight():
    # The examples in this section test field identities only. The modulus
    # divides C*z**k-1 and need not equal it as a positive integer.
    p, z, g = 257, 9, 64
    require(pow(z, g, p) == p - 1)
    u = pow(z, g // 4, p)
    counts = Counter()
    for k in range(2, 18, 2):
        q, r = divmod(g // 4, k)
        for d in range(1, 2 * p, 2):
            c = 2 * d * d
            if c * pow(z, k, p) % p != 1:
                continue
            D = 2 * d * pow(z, k // 2, p) % p
            sign = next(e for e in (1, -1) if (u * u + 1 - e * D * u) % p == 0)
            x = c**q
            if r < k // 2:
                lifts = (x*x + z**(2*r) - sign*2*d*x*z**(k//2+r),
                         d*z**(k//2-r)*(x*x + z**(2*r)) - sign*x)
                zone = "zero" if r == 0 else "lower"
            else:
                lifts = (c*x*x + z**(2*r-k) - sign*2*d*x*z**(r-k//2),)
                zone = "upper"
            require(all(v % 2 == 1 and v % p == 0 for v in lifts))
            counts[zone, sign] += 1
    require(len(counts) == 6 and sum(counts.values()) == 16)
    return counts


if __name__ == "__main__":
    signed_remainder(67, 4, 937, 1)
    signed_remainder(37, 32, 628208759809, 2)
    for (zone, sign), count in sorted(order_eight().items()):
        print(f"{zone}, sign={sign:+d}: {count} local lifts")
