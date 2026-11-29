"""Check the abstract two-chain obstruction. The inputs are weights, not prime rows."""


def check(width_parameter):
    x = width_parameter
    a = g = x * x
    small_chain = [1] * (x - 1)
    large_chain = [x - 1] + [x] * (x - 2)
    weights = small_chain + large_chain
    assert sum(weights) == g - 2
    assert max(small_chain) <= 1 + sum(large_chain)
    assert max(large_chain) <= 1 + sum(small_chain)

    # For fixed minimum weight it suffices to test the largest possible selected sum.
    for threshold in set(weights):
        assert threshold + sum(k for k in weights if k >= threshold) <= g

    # Each prefix of the second chain permits every prefix size of the first chain.
    intervals = (1 << x) - 1
    degrees = intervals
    prefix = 0
    for k in large_chain:
        prefix += k
        degrees |= intervals << prefix
    assert degrees == (1 << (g - 1)) - 1  # Every degree 0,...,g-2 occurs.
    multiples = sum(k for k in weights if k >= 2)
    assert 2 * g + 27 <= a + 2 * multiples
    # Even charging two binary units to every donor, plus 46 reserved units,
    # the scalar budget alone does not remove the example.
    assert 2 * len(weights) + 46 <= a + 1
    return a, len(weights), g - 2


if __name__ == "__main__":
    for exponent in range(4, 11):
        a, donors, total = check(2**exponent)
        print(f"a={a}, donors={donors}, internal supply={total}")
