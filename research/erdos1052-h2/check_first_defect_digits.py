"""Integer regression for first-defect frontier and full-cofactor expansions.

Run with Python 3, without -O. The exhaustive examples are synthetic forests
of odd integers. A separate small example uses genuine primes and seed-row
divisibility. None of these examples is asserted to be an H2 candidate.
"""

from collections import Counter
from dataclasses import dataclass
from itertools import combinations, product
from math import isqrt, prod


def node(*children, c=2, k=0):
    return c, k, children


def value(tree, z):
    c, k, children = tree
    return c * z**k * prod(value(child, z) for child in children) - 1


def nonempty_subsets(items):
    items = tuple(items)
    for size in range(1, len(items) + 1):
        yield from combinations(items, size)


def v2(n):
    assert n > 0
    return (n & -n).bit_length() - 1


@dataclass(frozen=True)
class Input:
    kind: str
    ancestors: frozenset
    x: int

    @property
    def weight(self):
        return len(self.ancestors) + v2(self.x)

    @property
    def unit(self):
        return self.x >> v2(self.x)


def inputs(roots, z):
    def walk(tree, path, ancestors):
        c, k, children = tree
        if c > 2:
            yield Input("vertex", ancestors, value(tree, z) - 1)
            return
        below = ancestors | {path}
        if k:
            yield Input("label", below, z**k - 1)
        for i, child in enumerate(children):
            yield from walk(child, path + (i,), below)

    return [source for i, root in enumerate(roots)
            for source in walk(root, (i,), frozenset())]


def cut_digits(roots, z, counts):
    items = inputs(roots, z)
    total = prod(value(root, z) for root in roots) - 1
    actual_sum = expansion = 0
    for subset in nonempty_subsets(items):
        union = frozenset().union(*(i.ancestors for i in subset))
        term = (1 << len(union)) * prod(i.x for i in subset)
        assert v2(term) >= max(i.weight for i in subset) + len(subset) - 1
        expansion += term
        if all(i.kind == "vertex" for i in subset):
            actual_sum += term
    assert expansion == total  # compare to the direct root product
    counts["cut expansions"] += 1
    if not total:
        return
    actual = [i for i in items if i.kind == "vertex"]
    aux = [i for i in items if i.kind == "label"]
    L = min([v2(total)] + [i.weight for i in aux])
    assert actual_sum % (1 << L) == 0
    if actual and aux:
        counts["mixed actual and auxiliary"] += 1
    if aux and L < v2(total):
        counts["auxiliary caps precision"] += 1
    if not actual:
        return
    M = min(i.weight for i in actual)
    shells = [[i for i in actual if i.weight == M + j] for j in range(3)]
    if M < L:
        assert len(shells[0]) % 2 == 0
    if len(shells[0]) != 2:
        return
    u, v = shells[0]
    d = M - len(u.ancestors & v.ancestors)
    xi, eta = u.unit, v.unit
    pair = xi + eta + (1 << d) * xi * eta
    if M + 2 <= L:
        assert (len(shells[1]) - (xi + eta) // 2 - (d == 1)) % 2 == 0
        counts["eq3 sibling" if d == 1 else "eq3 other"] += 1
        if not shells[1] and v2(u.x) == v2(v.x) == 1:
            assert (v2(u.x + 2) == 2) == (xi % 4 == 1)
            assert (v2(v.x + 2) == 2) == (eta % 4 == 1)
            assert ((xi - eta) % 4 == 0) == (d == 1)
    if M + 3 <= L:
        n01 = sum(len(i.ancestors & j.ancestors) == M - 1
                  for i in shells[0] for j in shells[1])
        n11 = sum(len(i.ancestors & j.ancestors) == M
                  for i, j in combinations(shells[1], 2))
        digit = pair + 2 * sum(i.unit for i in shells[1])
        assert (digit + 4 * (len(shells[2]) + n01 + n11)) % 8 == 0
        counts["eq4"] += 1
        counts["odd N01"] += n01 % 2
        counts["odd N11"] += n11 % 2
    B = M + v2(pair)
    next_weight = min((i.weight for i in actual if i.weight > M), default=None)
    if B < L:
        assert next_weight is not None and next_weight <= B
        n_next = sum(i.weight == next_weight for i in actual)
        assert n_next % 2 == (next_weight == B)
        counts["third at carry" if next_weight == B else "third below carry"] += 1
    end = L if next_weight is None else min(next_weight, L)
    for j in range(1, end - M + 1):
        mod = 1 << j
        assert eta % mod == (-xi * pow(1 + (1 << d) * xi, -1, mod)) % mod
        counts["isolated inverse j>=3"] += j >= 3


def full_expansion(roots, counts):
    """Möbius inversion checks every coefficient, including forbidden pairs."""
    cofactors, defects = {}, []

    def record(tree, path):
        c, _, children = tree
        cofactors[path] = c
        if c > 2:
            defects.append(path)
        for j, child in enumerate(children):
            record(child, path + (j,))

    for i, root in enumerate(roots):
        record(root, (i,))
    assert len(defects) <= 8
    # Switch local additive sources on/off while holding all multipliers c
    # fixed. At the all-on setting the evaluated forest is precisely V(1).
    def switched(tree, path, selected):
        c, _, children = tree
        base = c - 2 if path in selected else 0
        children_product = prod(1 + switched(ch, path + (i,), selected)
                                for i, ch in enumerate(children))
        return base + c * (children_product - 1)

    vals = {}
    for chosen in [()] + list(nonempty_subsets(defects)):
        s = frozenset(chosen)
        vals[s] = prod(1 + switched(root, (i,), s) for i, root in enumerate(roots)) - 1
    assert vals[frozenset(defects)] == prod(value(root, 1) for root in roots) - 1
    total = 0
    for chosen in nonempty_subsets(defects):
        s = frozenset(chosen)
        ancestors = {p[:j] for p in s for j in range(1, len(p))}
        if s & ancestors:
            term = 0
            counts["comparable zero"] += 1
        else:
            term = prod(cofactors[p] for p in ancestors) * prod(cofactors[p] - 2 for p in s)
            counts["antichain coefficients"] += 1
        mobius = sum((-1)**(len(s) - len(t)) * v for t, v in vals.items() if t <= s)
        assert mobius == term
        total += term
    assert total == vals[frozenset(defects)]
    counts["full expansions"] += 1


def defect_leaf(x):
    return node(c=x + 2)


def layouts(a, b, c, d, k):
    return [
        (node(a, b, node(c, d), k=k),),
        (node(node(a, c, k=k), node(b, d)),),
        (node(a, b, k=k), node(c, d)),
        (a, node(b, node(c, d, k=k))),
    ]


def prime(n):
    return n > 1 and all(n % i for i in range(2, isqrt(n) + 1))


def main():
    counts = Counter()
    # Real prime rows 313+1=2*157, 157+1=2*79, 79+1=16*5.
    real = node(node(node(c=16, k=1)))
    assert all(prime(p) for p in (5, 79, 157, 313))
    assert value(real, 5) == 313 == (5**4 + 1) // 2
    cut_digits((real,), 5, counts)
    # Real local row with an auxiliary input, no seed-row claim for 577.
    assert prime(577) and 577 == value(node(k=2), 17)
    cut_digits((node(k=2),), 17, counts)
    for xs in product(range(2, 17, 2), repeat=4):
        leaves = tuple(map(defect_leaf, xs))
        for k in (0, 2):
            for roots in layouts(*leaves, k):
                cut_digits(roots, 17, counts)
    # Include frozen sources with hidden descendants, deeper actual inputs,
    # nested and sibling coefficient defects, and all-flat/empty forests.
    cut_digits((node(node(node(c=6), c=4, k=1), node(k=2), k=4),), 17, counts)
    for cs in product((2, 4, 6), repeat=5):
        a, b, c, d, e = (node(c=t) for t in cs)
        full_expansion((node(node(a, b, c=cs[2]), d, c=cs[4]), e), counts)
        full_expansion((node(a, node(b, node(c, c=cs[0]), c=cs[1])), d, e), counts)
    full_expansion((), counts)
    # Isolated two-source cancellation to adjustable precision, with the
    # neighbouring odd residue checked to fail for j>=2.
    for j, d, xi in product(range(1, 17), range(1, 7), range(1, 32, 2)):
        mod = 1 << j
        eta = (-xi * pow(1 + (1 << d) * xi, -1, mod)) % mod
        assert eta % 2 == 1 and (xi + eta + (1 << d) * xi * eta) % mod == 0
        if j >= 2:
            assert (xi + eta + 2 + (1 << d) * xi * (eta + 2)) % mod != 0
        counts["inverse residue tests"] += 1
    required = ("mixed actual and auxiliary", "auxiliary caps precision", "eq3 sibling",
                "eq3 other", "eq4", "odd N01", "odd N11", "third at carry",
                "third below carry", "isolated inverse j>=3", "comparable zero",
                "antichain coefficients")
    assert all(counts[name] for name in required), counts
    for name, count in sorted(counts.items()):
        print(f"{name}: {count}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so every assertion is checked.")
    main()
