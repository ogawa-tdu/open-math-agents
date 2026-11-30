"""First exponents passing the individual and joint residue tests for 127 units."""

from functools import cache
from itertools import combinations, count

SEED = 65537
TOTAL = 127
OTHER_BASES = (20809, 21031, 22531, 23011, 24391)
POWERS = [SEED**k for k in range(TOTAL + 1)]


def allocations(total, slots, largest):
    """All nonincreasing positive partitions with no more than slots terms."""
    if total == 0:
        yield ()
    elif slots:
        lower = (total + slots - 1) // slots
        for part in range(min(largest, total), lower - 1, -1):
            for rest in allocations(total - part, slots - 1, part):
                yield (part, *rest)


def first_exponents(base, start, step, groups):
    result = [None] * 3
    for exponent in count(start, step):
        x = base**exponent

        @cache
        def individual(j):
            u = POWERS[j]
            return (u - x % u) * (u - 1) <= x

        @cache
        def joint(j, total):
            u = POWERS[j]
            residue = (x + 1) % u
            distance = min(residue, u - residue) if residue else u
            return distance * POWERS[total] < 2 * (x + 1)

        def passes(group):
            if not all(individual(j) for j in group):
                return False
            return all(
                joint(min(subset), sum(subset))
                for size in range(1, len(group) + 1)
                for subset in combinations(group, size)
            )

        for i in range(3):
            if result[i] is None and any(passes(group) for group in groups[i]):
                result[i] = exponent
        if all(value is not None for value in result):
            return result


if __name__ == "__main__":
    all_groups = list(allocations(TOTAL, 3, TOTAL))
    groups = [[g for g in all_groups if len(g) <= size] for size in (1, 2, 3)]
    assert [len(g) for g in groups] == [1, 64, 1408]
    rows = [(2, 16, 32, [4080, 2736, 2352]), (3967, 1, 2, [341, 229, 197])]
    rows.extend((w, 16, 16, [288, 192, 176]) for w in OTHER_BASES)
    for base, start, step, expected in rows:
        values = first_exponents(base, start, step, groups)
        assert values == expected
        print(base, *values)
