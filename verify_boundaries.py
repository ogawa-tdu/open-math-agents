"""Recheck the 82-set lower bound and the upper bound for every common-point family.

Python 3.8+; no third-party libraries. Ground elements are 1 through 13.
"""
from itertools import combinations
from pathlib import Path
import json


def is_progression(values):
    ordered = sorted(values)
    return bool(ordered) and (len(ordered) <= 2 or
        all(y - x == ordered[1] - ordered[0] for x, y in zip(ordered, ordered[1:])))


def lower_family():
    ground = set(range(1, 14))
    center = 7
    family = {frozenset({center}) | frozenset(others)
              for k in range(3) for others in combinations(sorted(ground - {center}), k)}
    for step in (1, 2, 3):
        window = tuple(center + i * step for i in (-2, -1, 0, 1, 2))
        family.remove(frozenset((window[0], center, window[3])))
        family.remove(frozenset((window[1], center, window[4])))
        family.update(map(frozenset, (window, window[:-1], window[1:])))
    return family


def from_mask(value):
    return frozenset(i for i in range(1, 14) if value & (1 << (i - 1)))


def check_common_point():
    masks = range(1, 2**13)
    sets = {s: from_mask(s) for s in masks}
    progressions = {s for s in masks if is_progression(sets[s])}
    all_triples = [s for s in masks if len(sets[s]) == 3]
    # can_contain[t] records all progressions containing that triple.
    can_contain = {t: [p for p in progressions if t & p == t] for t in all_triples}
    records = json.loads(Path(__file__).with_name("star-certificate.json").read_text())
    assert [v["center"] for v in records] == list(range(1,14))
    results = []
    for row in records:
        center = row["center"]
        contains = {s for s in masks if center in sets[s]}
        triples = [t for t in all_triples if t in contains]
        large_progressions = {p for p in progressions if p in contains and len(sets[p]) >= 4}
        allowed = {s for s in contains if len(sets[s]) <= 3} | large_progressions
        for a in contains - allowed:
            # A private triple T through center cannot be contained in another
            # member: such an intersection would be a progression P ⊆ A containing T.
            assert any(t & a == t and all(p & a != p for p in can_contain[t]) for t in triples)
        used = set()
        for t, p in row["pairs"]:
            assert t in triples and p in large_progressions and t not in used and p not in used
            assert not is_progression(sets[t] & sets[p])
            used.update((t,p))
        result = len(allowed) - len(row["pairs"])
        assert result == row["bound"] and result <= 82
        results.append(result)
    return results


if __name__ == "__main__":
    # Assertions form part of the verifier; refuse Python's optimized mode.
    if not __debug__:
        raise SystemExit("Please run Python without -O.")
    family = lower_family()
    assert len(family) == 82
    pairs = list(combinations(family, 2))
    assert all(is_progression(a & b) for a,b in pairs)
    print(f"Lower bound: {len(family)} sets, all {len(pairs)} pairs checked.")
    print("Upper bounds with designated common element 1,...,13:", check_common_point())
