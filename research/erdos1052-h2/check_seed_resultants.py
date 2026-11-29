"""Exact finite regression for seed-row polynomial resultants. Run with Python 3.

Coefficients are stored in ascending degree. Enumerated trees are algebraic
test inputs. Only the two named local witnesses are checked for primality and
actual shifted-factor and seed-row divisibility. Neither is an H2 candidate.
"""

from itertools import combinations, product
from math import comb, gcd, isqrt


def multiply(left, right):
    out = [0] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            out[i + j] += a * b
    return tuple(out)


def node(cofactor, label, *children):
    coeffs = (0,) * label + (cofactor,)
    for child in children:
        coeffs = multiply(coeffs, child)
    return (coeffs[0] - 1, *coeffs[1:])


def evaluate(coeffs, value):
    total = 0
    for c in reversed(coeffs):
        total = total * value + c
    return total


def determinant(matrix):
    """Bareiss elimination, checking every division in exact arithmetic."""
    n = len(matrix)
    if n == 0:
        return 1
    a = [row[:] for row in matrix]
    sign, previous = 1, 1
    for j in range(n - 1):
        pivot_at = next((i for i in range(j, n) if a[i][j]), None)
        if pivot_at is None:
            return 0
        if pivot_at != j:
            a[j], a[pivot_at] = a[pivot_at], a[j]
            sign = -sign
        pivot = a[j][j]
        for i in range(j + 1, n):
            for k in range(j + 1, n):
                numerator = pivot * a[i][k] - a[i][j] * a[j][k]
                value, rem = divmod(numerator, previous)
                assert rem == 0
                a[i][k] = value
            a[i][j] = 0
        previous = pivot
    return sign * a[-1][-1]


def resultant(f, q):
    m, n = len(f) - 1, len(q) - 1
    rows = []
    for coeffs, count in ((f, n), (q, m)):
        for pos in range(count):
            rows.append([0] * pos + list(reversed(coeffs)) + [0] * (count - 1 - pos))
    return determinant(rows)


def power_plus_one(exponent, shift=0):
    coeffs = [comb(exponent, j) * shift ** (exponent - j) for j in range(exponent + 1)]
    coeffs[0] += 1
    return tuple(coeffs)


def forest_polynomials():
    leaf = [node(c, k) for c, k in product((2, 4, 8, 16), (0, 1, 2, 4))]
    polys = set(leaf)
    for c, k in product((2, 4, 8), (0, 1, 2)):
        polys.update(node(c, k, child) for child in leaf)
    # Small branching trees, including pairs with different label parities.
    for first, second in combinations(leaf[:8], 2):
        polys.update(node(2, k, first, second) for k in (0, 1, 2))
    polys.add(node(2, 0, node(2, 0, node(16, 1))))
    return sorted(polys)


def test_seed_rows():
    polys = forest_polynomials()
    flat = 0
    tests = 0
    nontrivial = 0
    for f in polys:
        assert f[0] % 2 == 1 and all(c % 2 == 0 for c in f[1:])
        flat += evaluate(f, 1) == 1
        for g in (2, 4, 8):
            q = power_plus_one(g)
            norm = abs(resultant(f, q))
            assert norm % 2 == 1
            assert norm <= sum(abs(c) for c in f) ** g
            for z in (3, 5, 17):
                common = gcd(evaluate(f, z), z ** g + 1)
                assert norm % common == 0
                tests += 1
                nontrivial += common > 1
    print(f"seed rows: {len(polys)} distinct polynomials, {flat} with F(1)=1, "
          f"{tests} gcd checks, {nontrivial} nontrivial common divisors")


def test_shifted_resultants():
    tests = 0
    nontrivial = 0
    for k, degree in product((2, 4, 6, 8), (1, 2, 4, 8, 16, 32)):
        f = node(2, k)
        shifted = power_plus_one(degree, -1)
        norm = abs(resultant(f, shifted))
        assert norm % 2 == 1
        assert norm <= (2 ** (k + 1) + 1) ** degree
        if degree >= 16:
            assert norm < 2 ** (k * degree)
        for z in (3, 5, 17, 257):
            common = gcd(2 * z ** k - 1, (z - 1) ** degree + 1)
            assert norm % common == 0
            tests += 1
            nontrivial += common > 1
    print(f"shifted rows: {tests} gcd checks, {nontrivial} nontrivial common divisors")


def is_prime(n):
    return n >= 2 and all(n % r for r in range(2, isqrt(n) + 1))


def test_prime_witnesses():
    z, a, g, k = 3, 1, 8, 2
    p = evaluate(node(2, k), z)
    degree = g // (a * gcd(g, k))
    norm = abs(resultant(node(2, k), power_plus_one(degree, -1)))
    assert z == 2 ** a + 1 and is_prime(z) and is_prime(p)
    assert p == 17 and p + 1 == 2 * z ** k
    assert pow(z, g, p) == p - 1 and norm == 153 and norm % p == 0
    print("flat local prime witness: z=3, g=8, P=17, shifted resultant=153")

    z, g = 5, 4
    f1 = node(16, 1)
    f2 = node(2, 0, f1)
    f3 = node(2, 0, f2)
    lower, middle, root = (evaluate(f, z) for f in (f1, f2, f3))
    assert (lower, middle, root) == (79, 157, 313)
    assert all(is_prime(p) for p in (z, lower, middle, root))
    assert (lower + 1, middle + 1, root + 1) == (16 * z, 2 * lower, 2 * middle)
    assert z ** g + 1 == 2 * root
    assert evaluate(f3, 1) == 57 and 57 % (2 * g) == 1
    assert abs(resultant(f3, power_plus_one(g))) % root == 0
    print("nonflat local prime witness: z=5, g=4, prime chain=79,157,313, F(1)=57")


if __name__ == '__main__':
    test_seed_rows()
    test_shifted_resultants()
    test_prime_witnesses()
