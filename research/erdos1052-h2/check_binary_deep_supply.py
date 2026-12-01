"""Finite integer checks for BinaryDeepSupply.md. Run with Python 3, without -O."""
from collections import Counter
from math import gcd, isqrt


def prime_table(limit):
    least = list(range(limit + 1))
    for p in range(2, isqrt(limit) + 1):
        if least[p] == p:
            for n in range(p * p, limit + 1, p):
                if least[n] == n:
                    least[n] = p
    return least


def odd_prime_factors(n, least):
    while n > 1:
        p = least[n]
        if p != 2:
            yield p
        while n % p == 0:
            n //= p


def odd_divisors(n, least):
    while n % 2 == 0:
        n //= 2
    result = [1]
    while n > 1:
        p = least[n]
        original = list(result)
        power = 1
        while n % p == 0:
            n //= p
            power *= p
            result.extend(d * power for d in original)
    return sorted(x for x in result if x > 1)


def check_depth_two(a, q, p):
    k = ((p + 1) & -(p + 1)).bit_length() - 1
    u = (p + 1) >> k
    h = (q + 1) // p
    C, B = h * u, h + 1
    s = (2**a + 1) // q
    assert s * q == 2**a + 1 and q == C * 2**k - B
    d = a - 2 * k
    assert d >= 0 and 8 * k < 3 * a + 14
    x = 2**d
    t, remainder = divmod(s * B + 1, 2**k)
    assert remainder == 0
    e = t * C - x * B
    r = t * u - x
    assert min(e, r) > 0 and s * e == t*t + x
    assert 2**k * t * e * r == (e + x)*(r + x) + t*t*(e + r + x)
    assert 2**k * u * e * r == u*u*(e + x) + (r + x)*(e + r + x)
    if k >= d:
        assert (e*r + t*t*(e+r)) % x == 0
        assert (u*u*e + r*(e+r)) % x == 0


def check_path(a, root, parent, D, T, depth, least, stats):
    for p in odd_prime_factors(parent + 1, least):
        h = (parent + 1) // p
        new_D, new_T = D * h, T + D
        k = ((p + 1) & -(p + 1)).bit_length() - 1
        C = new_D * ((p + 1) >> k)
        B = new_D + new_T
        assert root == C * 2**k - B and 3 <= B < min(root, 2*C)
        assert gcd(B, C) == 1 and pow(2, 2*a, root) == 1
        assert pow(B, 2*a, root) == pow(C, 2*a, root)
        stats['prime paths'] += 1
        stats['max edges'] = max(stats['max edges'], depth + 1)
        check_path(a, root, p, new_D, new_T, depth + 1, least, stats)


def check_congruence_estimate(stats):
    # Enumerate relaxed data for the size estimate, even where no prime path occurs.
    for d in range(9):
        x = 2**d
        for r in range(1, x + 1):
            for t in range(1, 2*x + 1):
                u, rem = divmod(r + x, t)
                if rem:
                    continue
                for e in range(1, x + 1):
                    if (e*r + t*t*(e+r)) % x or (u*u*e + r*(e+r)) % x:
                        continue
                    numerator = (t*t+x)*(e+x)*(r+x)
                    denominator = t*e*r
                    assert numerator**2 <= 96**2 * x**5 * denominator**2
                    key = 'small t' if t*t <= x else 'large t'
                    stats[key] += 1


def main():
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    limit = 50000
    least = prime_table(limit + 1)
    stats = Counter()
    for a in range(16, 129):
        for q in range(3, limit + 1, 2):
            if pow(2, a, q) != q - 1:
                continue
            for p in odd_divisors(q + 1, least):
                check_depth_two(a, q, p)
                stats['odd-divisor pairs'] += 1
            if least[q] == q:
                check_path(a, q, q, 1, 0, 0, least, stats)
    check_congruence_estimate(stats)
    assert stats['max edges'] >= 4
    assert min(stats['small t'], stats['large t']) > 0
    print('16 <= a <= 128, 1 < q <= 50000; relaxed exponents 0 <= d <= 8')
    for name in ['odd-divisor pairs', 'prime paths', 'max edges', 'small t', 'large t']:
        print(f'{name}: {stats[name]}')


if __name__ == '__main__':
    main()
