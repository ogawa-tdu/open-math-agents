"""Exact finite constants in TwoRootBudget.md. Run with ordinary Python 3."""

R = 3967
BASES = (15391, 15619, 16651, 17029, 17839, 18121)


def s(x):
    n = x * x - 1
    return (n & -n).bit_length() - 2


def cases(w):
    # R**e * w**f is strictly below 2**256. Both exponents are positive.
    e = 1
    while R**e * w < 2**256:
        f = 1
        while R**e * w**f < 2**256:
            left, right = R**e, w**f
            a, b = s(left), s(right)
            if min(a, b) >= 7:
                c = s(left * right)
                yield c, c - a - b, min(a, b) - 7
            f += 1
        e += 1


def main():
    expected = {
        15391: (5, 37, 12, -3, 1),
        15619: (2, 0, None, None, None),
        16651: (2, 0, None, None, None),
        17029: (2, 0, None, None, None),
        17839: (4, 13, 13, -1, 1),
        18121: (3, 2, 8, -6, 0),
    }
    assert s(R) == 7
    for w in BASES:
        rows = list(cases(w))
        result = s(w), len(rows), *(max(col) for col in zip(*rows))
        if not rows:
            result = (*result, None, None, None)
        assert result == expected[w]
        print(w, result)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so every assertion is checked.")
    main()
