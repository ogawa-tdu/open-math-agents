"""Exact reproduction of the two WCert rows in the proposed #92981 refinement."""
from fractions import Fraction


def comp(n, d):
    assert 1 < d < n and n % d == 0


def eval_tree(s, tree):
    kind, *data = tree
    if kind in (2, 8):
        if kind == 8:
            comp(2*s - 1, data[0])
        return Fraction(s + 1, s) * eval_tree(kind*s - 1, data[-1])
    assert kind in (32, 128)
    for m, d in zip((2, 8, 32), data):
        comp(m*s - 1, d)
    assert len(data) == (2 if kind == 32 else 3)
    return Fraction(s + 1, s) * Fraction(kind*s, kind*s - 2)


ROWS = (
    (16519, (32, 7, 5), (2, (8, 569, (2, (128, 5, 7, 5)))), 331, 11),
    (21031, (2, (8, 83, (2, (128, 5, 7, 5)))), (128, 97, 5, 7), 11, 17),
)


if __name__ == "__main__":
    target = Fraction(100004460, 100000000)
    for w, c2, c8, d32, d128 in ROWS:
        comp(32*w - 1, d32)
        comp(128*w - 1, d128)
        base = eval_tree(2*w - 1, c2) * eval_tree(8*w - 1, c8)
        old = base * Fraction(192*w, 192*w-4)
        new = base * Fraction(768*w, 768*w-4)
        assert new < target < old
        print(f"W={w}: revised factor {new}, exact surplus {target-new},"
              f" old/new excess in ppm {float((old-1)*10**6):.8f} / {float((new-1)*10**6):.8f}")
    floor = Fraction(4196191, 4194304) / Fraction(100000002, 100000000)
    cap = Fraction(1000404926, 1000000000) * Fraction(100000032,100000000) * target
    assert cap < floor
    print(f"Strict packing margin at the shared threshold: {floor-cap}")
