"""Exact prefix/abundance certificate for the exceptional H2 triples.

The arithmetic at the finite cutoff is from the handoff's verify_fixed_pair.
An eligible integer outside the cutoff is bounded by its entire increasing
path. Every simple prime may be the predecessor of at most one successor.
Run next to the extracted handoff with --w W --split S --limit X.
"""
import argparse
from fractions import Fraction as F
from math import ceil, prod
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'zip' /
                       'erdos1052-h2-finite' / 'independent' / 'joint'))
import verify_fixed_pair as original


def project(w, x, cutoff, forced=(), output=None):
    original.W, original.LIMIT = w, x
    original.REPEATED = frozenset((original.R, w, original.Z))
    original.is_prime.cache_clear()
    # Verify every prime accepted up to x by the original trial-division code.
    if original.TRIAL_PRIMES[-1] ** 2 < x:
        from math import isqrt
        original.TRIAL_PRIMES = original.primes_up_to(isqrt(x))
    universe = original.eligible_universe()
    base = set(original.MANDATORY)
    deps = {p: set(original.simple_factors(p, universe)) for p in universe}
    top = sorted(set(universe)-base)
    roots = [p for p in top if not deps[p]]
    weights = {p:original.log_interval(F(1,p)) for p in top}
    target = original.log_interval(F(2) / prod(F(p+1,p) for p in base)-1)
    scale = original.SCALE
    repeated = original.REPEATED
    smooth_tail = prod(F(p,p-1) for p in repeated) - sum(
        F(1,h) for h in original.smooth_products((2,*sorted(repeated)), x+1) if h%2 == 0)
    # Every new root q>x has q+1 even and smooth and its total path weight
    # is at most 2/(q-1) <= [2(x+2)/x]/(q+1).
    rootcap = F(2*(x+2), x) * smooth_tail
    # Test a>64; the handoff yields e odd >=3, f>=16; g even.
    powers = F(1,2**64)+F(1,original.R**7)+F(1,w**16)+F(1,original.Z**128)
    remote = ceil(scale*(rootcap+powers))
    surviving_prefixes = {}
    low_witnesses = {}
    nodes = 0
    nrows = 0
    mandatory = None
    examples = []
    def walk(todo, present, spent, low, high):
        nonlocal nodes, nrows, mandatory
        nodes += 1
        if low > target[1]:
            return
        possible = set(present)
        live=[]
        for p in todo:
            if deps[p] <= possible and deps[p].isdisjoint(spent):
                possible.add(p)
                live.append(p)
        if not set(forced) <= possible:
            return
        # Excluding finite successors does not exclude a successor beyond x.
        crossing = ceil(F(2*scale,x-1))
        best = {}
        upper = high+remote
        for p in reversed(live):
            path = weights[p][1]+max(crossing,best.get(p,0))
            if deps[p]:
                h = min(deps[p])
                best[h] = max(best.get(h,0),path)
            else:
                upper += path
        upper += sum(max(crossing,best.get(p,0)) for p in present-spent)
        if upper < target[0]:
            return
        if not live or live[0]>cutoff:
            key = tuple(sorted(p for p in present-base if p<=70_000_000))
            surviving_prefixes[key] = surviving_prefixes.get(key,0)+1
            if len(low_witnesses.get(key, ())) != 3:
                from itertools import combinations
                local = prod(F(p+1,p) for p in present)
                available = [r for r in live if r > cutoff and deps[r] <= present and deps[r].isdisjoint(spent) and local*(r+1) < 2*r]
                for b, c in combinations(available, 2):
                    if not deps[b].isdisjoint(deps[c]):
                        continue
                    if 2*b*c < local*(b+1)*(c+1):
                        low_witnesses[key] = [sorted(present), b, c]
                        break
                if len(low_witnesses.get(key, ())) != 3:
                    running, outside, occupied = local, [], set()
                    for vertex in available:
                        if deps[vertex].isdisjoint(occupied):
                            occupied.update(deps[vertex])
                            outside.append(vertex)
                            running *= F(vertex+1, vertex)
                            if running > 2:
                                witness = [sorted(present), *outside]
                                if key not in low_witnesses or len(witness) < len(low_witnesses[key]):
                                    low_witnesses[key] = witness
                                break
            nrows+=1
            mandatory=set(present) if mandatory is None else mandatory & present
            if len(examples)<3:
                examples.append((sorted(present-base), target[0]-high, upper-target[0]))
            return
        p=live[0]
        if p not in forced:
            walk(live[1:],present,spent,low,high)
        walk(live[1:],present|{p},spent|deps[p],low+weights[p][0],high+weights[p][1])
    walk(top,base,{3,5,7,19,31},0,0)
    print('surviving low projections:',len(surviving_prefixes),'out of the previous 21; descendant counts:',list(surviving_prefixes.values()),'with individually admissible compatible shifts crossing abundance 2 in',len(low_witnesses),'old projections',flush=True)
    print("numbers of simultaneous outside vertices:",[len(v)-1 for v in low_witnesses.values()],flush=True)
    if output:
        import json
        records = [{"support": chosen, "added": more}
                   for chosen, *more in low_witnesses.values()]
        Path(output).write_text(json.dumps(records, indent=2)+"\n", encoding="utf-8")
    print(w, 'vertices',len(universe),'roots',len(roots),'nodes',nodes,'rows',nrows,
          'mandatory',sorted((mandatory or set())-base),'examples',examples,flush=True)


if __name__ == '__main__':
    a=argparse.ArgumentParser()
    a.add_argument('--w',type=int,required=True)
    a.add_argument('--limit',type=int,default=10**12)
    a.add_argument('--split',type=int,default=50_000_000)
    a.add_argument('--write-witnesses', metavar='JSON')
    args=a.parse_args()
    project(args.w,args.limit,args.split,output=args.write_witnesses)

