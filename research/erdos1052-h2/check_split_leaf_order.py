"""Small numerical examples of the Hilbert-symbol transfer in SplitLeafOrder.md.

Only the transfer is tested here. The examples satisfy its local precision
and squarefree two-factor hypotheses. They are not H2 examples.
"""

from math import isqrt


# g, z, P, V, exponent of z representing the tame symbol for 2 at P.
CASES = (
    (2, 33, 5, 109, 3),
    (2, 97, 5, 941, 1),
    (2, 161, 13, 997, 3),
    (4, 385, 641, 17137793, 2),
    (4, 641, 81569, 1034849, 2),
    (4, 897, 641, 504988801, 2),
)


def check(test, message):
    if not test:
        raise ValueError(message)


def binary_valuation(n):
    return (n & -n).bit_length() - 1


def prime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p) + 1))


def verify(g, z, p, v, first_symbol):
    n = 2 * g
    a = binary_valuation(z - 1)
    check(g & (g-1) == 0 and a*g-1 > 2*g*binary_valuation(n), "local precision")
    check(p != v and prime(p) and prime(v) and 2*p*v == z**g+1, "factorization")
    logarithms = []
    for root in (p, v):
        check((root-1) % n == 0, "residue group size")
        powers = {pow(z, j, root): j for j in range(n)}
        check(len(powers) == n, "order of z")
        logarithms.append([powers[pow(2 * pow(z, k, root), (root-1)//n, root)]
                           for k in range(n)])
    left, right = logarithms
    check(left[0] == first_symbol, "unexpected symbol at P")
    check(all((x+y) % n == 0 for x, y in zip(left, right)), "reciprocity mismatch")


if __name__ == "__main__":
    for case in CASES:
        verify(*case)
    print("Verified all 36 pairs of inverse power-residue symbols in six toy factorizations.")
