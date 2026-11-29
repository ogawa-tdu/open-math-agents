"""Direct polynomial check for the signed truncation in NearRootDonors.md."""
from math import prod
from random import Random


def multiply(a, b):
    result = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            result[i + j] += x * y
    return result


def polynomial(tree):
    c, k, children = tree
    p = [1]
    for child in children:
        p = multiply(p, polynomial(child))
    p = [0]*k + [c*x for x in p]
    p[0] -= 1
    return p


def random_tree(rng, size):
    groups = []
    left = size - 1
    while left:
        take = rng.randint(1, left)
        groups.append(random_tree(rng, take))
        left -= take
    return rng.choice((2, 2, 4, 6)), rng.choice((0, 0, 1, 2, 3, 5)), groups


def eligible_paths(tree, cap, path=(), weight=0):
    _, label, children = tree
    weight += label
    if label and weight <= cap:
        yield path
    if weight <= cap:
        for index, child in enumerate(children):
            yield from eligible_paths(child, cap, path + (index,), weight)


def signed_path(tree, path):
    c, k, children = tree
    selected = path[0] if path else None
    cofactor = c * prod(polynomial(child)[0] for index, child in enumerate(children)
                        if index != selected)
    tail = signed_path(children[selected], path[1:]) if path else []
    return [(cofactor, k)] + tail


def main():
    rng = Random(55857)
    checked = negative = 0
    for _ in range(1500):
        tree = random_tree(rng, rng.randint(3, 12))
        original = polynomial(tree)
        for cap in range(1, 8):
            candidates = list(eligible_paths(tree, cap))
            if not candidates:
                continue
            deepest = max(candidates, key=len)
            if any(deepest[:len(p)] != p for p in candidates):
                continue
            path = signed_path(tree, deepest)
            compressed = [1]
            for c, k in reversed(path):
                compressed = [0]*k + [c*x for x in compressed]
                compressed[0] -= 1
            padded = compressed + [0]*cap
            if padded[:cap+1] != (original + [0]*cap)[:cap+1]:
                raise ArithmeticError((tree, cap, deepest))
            checked += 1
            negative += any(c < 0 for c, _ in path)
    if not negative or checked <= negative:
        raise ArithmeticError("Both signs should occur in this sample")
    print(f"{checked} polynomial truncations, including {negative} signed paths with a negative multiplier")


if __name__ == "__main__":
    main()
