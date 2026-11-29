"""Bound the supply still available above an exactly specified finite support.

Pass the directory containing the handoff's regular17029.py on the command line.
The auxiliary prime tests discard only proven composites.
"""
from fractions import Fraction as F
from math import ceil, prod
from functools import lru_cache
from pathlib import Path
import sys

handoff = (Path(sys.argv[1]) if len(sys.argv) > 1 else
           Path(__file__).resolve().parent)
sys.path.insert(0, str(handoff))
from regular17029 import COMMON, CUTOFF, R, SEVEN, SPECIAL, SPLIT, W, graph, prime, projections, smooth

Y = 10**18
SCALE = 10**25


def possible_prime(p):
    return p % 3 == 1 and all(p % v for v in (5,7,11,13,17,19,23,29,31,37,41,43)) and all(pow(v,p-1,p)==1 for v in (2,3))


@lru_cache(None)
def path_upper(q, depth=3):
    # Every simple prime below 223 is already used, and every possible vertex is 1 modulo 3.
    # A path successor r=h*q-1 with h<223 has h in {2,8,32,128}.
    if not depth:
        return ceil(F(2*SCALE,q-1))
    following=ceil(F(2*SCALE,224*q-2))
    for h in (2,8,32,128):
        r=h*q-1
        if ceil(F(2*SCALE,r-1))>following and possible_prime(r):
            following=max(following,path_upper(r,depth-1))
    return ceil(F(SCALE,q))+following


def starts(available, seed):
    """Upper mass of all donor paths originating above X; grouped by small dependencies."""
    bases = [2,R,W] if seed is None else [2,R,W,seed]
    factors = list(sorted(s for s in smooth(bases,Y+1) if s%2 == 0))
    reciprocal = prod(F(b,b-1) for b in bases[1:]) - sum(F(1,s) for s in factors)
    root_upper = ceil(SCALE*2*F(Y+2,Y)*reciprocal)
    if seed is None:
        # All starts with a moving z in q+1, allowing every unspent simple divisor.
        # The simple abundance product is at most 2 on any candidate.
        root_upper += ceil(SCALE*4*F(CUTOFF+2,CUTOFF)*F(R,R-1)*F(W,W-1)/10**15)
    records=[]

    def generate(index, u, mask):
        for s in factors:
            q = s*u-1
            if q > Y:
                break
            if q > CUTOFF and possible_prime(q):
                records.append((mask,path_upper(q),q))
        for j in range(index,len(available)):
            t = u*available[j]
            if 2*t-1 > Y:
                break
            generate(j+1,t,mask|(1<<j))

    generate(0,1,0)
    zmin=10**15 if seed is None else seed
    power_bound = ceil(SCALE*(F(1,2**64)+F(1,R**7)+F(1,W**64)+F(1,zmin**2)))
    return root_upper+power_bound,records


def supports(row,deps):
    small = SEVEN | COMMON | set(row)
    spent = {3,5,7,19,31}
    for p in sorted(small-SEVEN):
        assert set(deps[p])<=small and spent.isdisjoint(deps[p])
        spent.update(deps[p])
    big = sorted(k for k in deps if k>SPLIT)

    def visit(index,chosen,used,ratio):
        yield chosen, chosen-used, ratio
        for i in range(index,len(big)):
            v=big[i]
            need=set(deps[v])
            if need<=chosen and used.isdisjoint(need):
                yield from visit(i+1,chosen|{v},used|need,ratio*F(v+1,v))

    yield from visit(0,small,spent,prod(F(p+1,p) for p in small))


def check_seed(seed,rows):
    deps=graph({R,W,SPECIAL} if seed==SPECIAL else {R,W})
    survivors=[]
    for row in rows:
        all_small=[(c,d,r) for c,d,r in supports(row,deps) if r<2]
        pool=sorted(set.union(*(d for _,d,_ in all_small)))
        bits={p:1<<j for j,p in enumerate(pool)}
        common, recs = starts(pool,seed)
        far=ceil(F(2*SCALE,Y))
        survivors_row=0
        if row == (1769281,33548287,33554167):
            first, second = 32229558271, 35712401407
            assert first+1 == 2**11*R**2 and second+1 == 2**21*W
            assert prime(first) and prime(second)
            closest = max(r for _,_,r in all_small)
            factors = [F(first+1,first), F(second+1,second)]
            assert all(closest*v < 2 for v in factors)
            assert closest*prod(factors) > 2
            print('pure root witness: floor(10^22 * relative deficit)', (10**22*(1-closest/2)).__floor__())

        for chosen,unused,ratio in all_small:
            mask=sum(bits[p] for p in unused)
            by_head={bits[p]:far for p in unused}
            root_variable=0
            q_floor = ratio//(2-ratio)
            for req,weight,q in recs:
                if q <= q_floor or req&mask != req:
                    continue
                if req:
                    bit=req&-req
                    by_head[bit]=max(by_head[bit],weight)
                else:
                    root_variable+=weight
            bound=common+root_variable+sum(by_head.values())
            # log(2/P) >= 1-P/2; strict separation is enough.
            gap=(1-ratio/2)*SCALE
            if bound>=gap:
                survivors_row+=1
        print('row',row,'survive',survivors_row,'of',len(all_small),'root+four',common,flush=True)
        survivors.append(survivors_row)
    print('seed',seed,'survivors per projection',survivors,flush=True)
    return survivors


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    assert (R**3+1)%619==0
    rows=sorted(projections(False))
    assert set(rows)==projections(True)
    for z in (SPECIAL,4485296422913,76861124116481,None):
        expected=[15,28,7,23,20,139,135 if z==SPECIAL else 134,167]
        assert check_seed(z,rows)==expected
