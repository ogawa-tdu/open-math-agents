"""Exact small tests for the coefficient and two-digit bounds. Run with Python 3."""

from dataclasses import dataclass
from fractions import Fraction
from itertools import product
from math import gcd


def multiply(left, right):
    result = [0] * (len(left) + len(right) - 1)
    for i, a in enumerate(left):
        for j, b in enumerate(right):
            result[i + j] += a * b
    return result


@dataclass
class Tree:
    poly: list
    cost: int
    binary_min: int
    leaves: int


def root(children, label, cofactor):
    polynomial = [cofactor]
    cost = cofactor
    binary_min = (0, 2, 1)[label]
    for child in children:
        polynomial = multiply(polynomial, child.poly)
        cost *= child.cost
        binary_min += child.binary_min
    polynomial = [0] * label + polynomial
    polynomial[0] -= 1
    return Tree(polynomial, cost, binary_min, sum(c.leaves for c in children) or 1)


def check_coefficients(poly, cost, binary_min, size, leaves):
    count_bound = (size + 1) ** leaves
    linear = poly[1] if len(poly) > 1 else 0
    assert poly[0] % 2 == 1 and linear % 2 == 0
    assert abs(poly[0]) * 2**binary_min <= count_bound * cost
    assert abs(linear) * 2**binary_min <= 4 * count_bound * cost


def test_trees():
    levels = [[]]
    for size in range(1, 6):
        children = [()] if size == 1 else [(child,) for child in levels[size - 1]]
        for i in range(1, size - 1):
            children.extend(product(levels[i], levels[size - 1 - i]))
        trees = []
        for group in children:
            for label, cofactors in enumerate(((2, 6), (4, 8), (2, 6))):
                for cofactor in cofactors:
                    tree = root(group, label, cofactor)
                    check_coefficients(tree.poly, tree.cost, tree.binary_min, size, tree.leaves)
                    trees.append(tree)
        levels.append(trees)
    pairs = 0
    for size in range(2, 5):
        for i in range(1, size):
            for left, right in product(levels[i], levels[size - i]):
                check_coefficients(multiply(left.poly, right.poly), left.cost * right.cost,
                                   left.binary_min + right.binary_min, size,
                                   left.leaves + right.leaves)
                pairs += 1
    return sum(map(len, levels)), pairs


def test_digits():
    cases = 0
    for z in (3, 5, 7, 9, 17, 33):
        for o in range(-19, 20, 2):
            for d in range(-20, 21, 2):
                unit = 2 * (o + z*d)
                if gcd(unit, z) != 1:
                    continue
                e0 = pow(unit, -1, z*z)
                for e in (e0, e0 - z*z):
                    h, remainder = divmod(2*e*o-1, z)
                    assert remainder == 0 and (unit * e - 1) % (z*z) == 0
                    carry = h*o + d
                    assert carry % z == 0 and carry % 2 == 1 and abs(carry) >= z
                    cases += 1
    return cases


def test_thresholds():
    assert 3 * Fraction(9, 8)**3 + 2 < 7
    assert Fraction(17, 16)**4 < 2 and Fraction(54, 53) < Fraction(17, 16)
    for t, target in ((52, Fraction(1, 4)), (64, Fraction(1, 25))):
        assert Fraction(28*(t+1), 2**(t//4)) + Fraction(18, 2**t) < target


if __name__ == "__main__":
    trees, forests = test_trees()
    print(f"{trees} ordered trees, {forests} ordered pairs of trees, {test_digits()} signed jets")
    test_thresholds()
    print("Both numerical thresholds verified.")
