"""Eight necessary projections for the regular Erdős 1052 H2 branch w=17029.
Run with Python 3.9+ and assertions enabled. No external dependencies.
"""
from fractions import Fraction as F
from functools import lru_cache
from math import ceil, floor, isqrt, prod

R, W, SPECIAL, CUTOFF, SPLIT = 3967, 17029, 167772161, 4_000_000_000, 100_000_000
SEVEN = {3, 5, 7, 19, 31, 223, 607}
FORCED = SEVEN | {8191, 16381, 19423, 34057}
COMMON = {7933, 8191, 16381, 19423, 34057, 63463, 68113, 126943, 131071,
          155383, 524287, 544903, 544927, 1048573, 4194271}
SCALE = 10**22


def powers(b, bound):
    t = 1
    while t <= bound:
        yield t
        t *= b


@lru_cache(None)
def prime(n):
    if n < 2 or n % 2 == 0:
        return n == 2
    return all(n % d for d in range(3, isqrt(n)+1, 2))


def smooth(bases, bound):
    if not bases:
        yield 1
        return
    for v in powers(bases[0], bound):
        for u in smooth(bases[1:], bound // v):
            yield v*u


def odd_parts(bases, repeated, start, limit, value, deps):
    yield value, deps
    for i in range(start, len(bases)):
        p = bases[i]
        if p*value > limit:
            break
        if p in repeated:
            yield from odd_parts(bases, repeated, i, limit, value*p, deps)
        else:
            yield from odd_parts(bases, repeated, i+1, limit, value*p, deps+(p,))


def graph(repeated):
    simple = {223, 607}
    dependencies = {}
    while True:
        factors = sorted(simple | repeated)
        for u, deps in odd_parts(factors, repeated, 0, (CUTOFF+1)//2, 1, ()):
            shifted = u*(2 if u%3 == 1 else 4)
            while shifted <= CUTOFF+1:
                p = shifted-1
                if p >= 2223 and p not in repeated and prime(p):
                    dependencies[p] = deps
                shifted *= 4
        if dependencies.keys() <= simple:
            return dependencies
        simple.update(dependencies)


def logs(x):
    # Alternating Taylor bounds, with outward integer rounding.
    assert 0 < x < 1
    lo = x-x*x/2+x**3/3-x**4/4
    return floor(SCALE*lo), ceil(SCALE*(lo+x**5/5))


def projections(known):
    zmin = SPECIAL if known else 2**32
    repeated = {R,W,SPECIAL} if known else {R,W}
    deps = graph(repeated)
    roots = [p for p,ds in deps.items() if not ds]
    assert all(p in deps for p in FORCED-SEVEN)
    # 3,5,7,19,31 are already consumed. The explicit heads use 223 and 607 as appropriate.
    used = {3,5,7,19,31}
    for p in sorted(FORCED-SEVEN):
        assert set(deps[p]) <= FORCED and used.isdisjoint(deps[p])
        used.update(deps[p])
    logratio = logs(F(2)/prod(F(p+1,p) for p in SEVEN)-1)
    weights = {p: logs(F(1,p)) for p in deps}
    # Sum 1/s over all even smooth integers s, then remove those <=CUTOFF+1.
    all_smooth = F(R,R-1)*F(W,W-1)*F(zmin,zmin-1)
    finite = sum(F(1,s) for s in smooth([2]+sorted(repeated), CUTOFF+1) if s%2==0)
    head_tail = 2*F(CUTOFF+2,CUTOFF)*(all_smooth-finite)
    crossing_tail = F(2*(len(roots)+3),CUTOFF-1)
    # 64|f proved with small primes below. The unrefined e>=3 suffices here.
    powers_tail = F(1,2**64)+F(1,R**3)+F(1,W**64)+F(1,zmin**2)
    tail = ceil(SCALE*(head_tail+crossing_tail+powers_tail))
    layouts = []

    def visit(todo, included, consumed, low, high):
        if low > logratio[1]:
            return
        # Keep individually reachable vertices; ignoring incompatibilities here is safe above.
        possible = set(included)
        live = []
        for p in todo:
            ds = deps[p]
            if all(d in possible and d not in consumed for d in ds):
                live.append(p)
                possible.add(p)
        best = {}
        upper = high+tail
        for p in reversed(live):
            path = weights[p][1]+best.get(p,0)
            if deps[p]:
                parent = min(deps[p])
                best[parent] = max(best.get(parent,0),path)
            else:
                upper += path
        upper += sum(best.get(p,0) for p in included-consumed)
        if upper < logratio[0]:
            return
        if not live or live[0] > SPLIT:
            layouts.append(included-SEVEN)
            return
        p = live[0]
        visit(live[1:], included, consumed, low, high)
        visit(live[1:], included|{p}, consumed|set(deps[p]), low+weights[p][0], high+weights[p][1])

    charged = FORCED-SEVEN
    visit(sorted(deps.keys()-FORCED), FORCED, used,
          sum(weights[p][0] for p in charged), sum(weights[p][1] for p in charged))
    assert len(layouts) == 8 and set.intersection(*layouts) == COMMON
    print('seed', zmin, 'vertices',len(deps),'roots',len(roots),'scaled tail upper', tail)
    return {tuple(sorted(row-COMMON)) for row in layouts}


def main():
    witnesses = [13,269,41,17,45569,257]
    for k,p in enumerate(witnesses):
        assert prime(p) and pow(W, 2**k, p) == p-1
        assert (p < 2223 and p not in SEVEN) or (p%3 == 2 and p < SPECIAL and p not in SEVEN)
    fixed, moving = projections(True), projections(False)
    assert fixed == moving
    print('common beyond seven:', *sorted(COMMON))
    for row in sorted(fixed):
        print('remaining below 10^8:', *row)


if __name__ == '__main__':
    main()
