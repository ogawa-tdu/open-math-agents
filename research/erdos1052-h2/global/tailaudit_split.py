"""Branch on specific large path starts with exact partial abundance."""
from fractions import Fraction as F
from math import ceil
from functools import lru_cache
import sys
from tailaudit import R,W,SPECIAL,SCALE,Y,graph,projections,starts,supports,possible_prime,path_upper

DECISION_LIMIT=100


def div_up(x,y):
    return (x+y-1)//y


@lru_cache(None)
def possible_children(q):
    return tuple(r for h in (2,8,32,128) if possible_prime(r:=h*q-1))


def descendants(q,floor):
    # q is present. All its actual later vertices exceed floor.
    fallback=div_up(2*SCALE,max(224*q-2,floor))
    return max([fallback]+[path_upper(r,2) for r in possible_children(q) if r>floor])


def run_seed(seed, rows):
    deps=graph({R,W,SPECIAL} if seed==SPECIAL else {R,W})
    output=[]
    for row in rows:
        data=[(c,u,r) for c,u,r in supports(row,deps) if r<2]
        pool=sorted(set.union(*(u for c,u,r in data)))
        bits={p:1<<i for i,p in enumerate(pool)}
        fixed,recs=starts(pool,seed)
        recs.sort(key=lambda e:e[2])
        survivors=0
        n_nodes=0
        max_depth=0
        capped=0
        resolved=0
        witness_data=None

        def check(num,den,free,selected,opts,depth=0):
            nonlocal n_nodes,max_depth,capped,resolved,witness_data
            n_nodes+=1
            max_depth=max(depth,max_depth)
            diff=2*den-num
            if diff<=0:
                return False
            floor=num//diff
            gap=div_up(diff*SCALE,2*den)
            far=div_up(2*SCALE,max(Y,floor))
            # Far root + repeated-power bounds and continuing paths of selected starts.
            fixed_now=fixed + far*free.bit_count() + sum(descendants(q,floor) for q in selected)
            if fixed_now>=gap:
                resolved+=1
                if witness_data is None or depth>witness_data[0]:
                    witness_data=(depth,selected,div_up(diff*SCALE,2*den),fixed_now,floor)
                return True
            pure=0
            largest={}
            choices=[]
            for req,w,q in opts:
                if q<=floor or req&free!=req:
                    continue
                choices.append((req,w,q))
                if req:
                    bit=req&-req
                    largest[bit]=max(largest.get(bit,far),w)
                else:
                    pure+=w
            if fixed_now+pure+sum(w-far for w in largest.values())<gap:
                return False
            if depth==DECISION_LIMIT:
                capped+=1
                return True
            req,w,q=choices[0]
            rest=choices[1:]
            # Inclusion or exclusion exhausts genuine supports.
            return (check(num*(q+1),den*q,free^req,selected+(q,),rest,depth+1)
                    or check(num,den,free,selected,rest,depth+1))

        for c,u,r in data:
            survivors+=bool(check(r.numerator,r.denominator,sum(bits[p] for p in u),(),recs))
        output.append(survivors)
        print('split',seed,row,survivors,'visits',n_nodes,'max depth',max_depth,
              'depth-limit',capped,'tail witnesses',resolved,flush=True)
        assert capped==0
    return output

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    rows=sorted(projections(True))
    assert set(rows)==projections(False)
    for seed in (SPECIAL,4485296422913,76861124116481,None):
        result=run_seed(seed,rows)
        assert result==[15,28,7,23,15,137,126 if seed==SPECIAL else 124,157 if seed==SPECIAL else 155]
        print('result',seed,result,flush=True)

