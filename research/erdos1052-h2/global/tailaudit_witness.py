"""Construct locally compatible finite supports through Y shared by all regular seeds."""
from fractions import Fraction as F
from tailaudit import R,W,SPECIAL,SCALE,Y,graph,projections,starts,supports

from functools import lru_cache
from math import gcd, prod


def probable(n):
    for p in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n%p==0:
            return n==p
    d=n-1
    s=0
    while d%2==0:
        d//=2
        s+=1
    for a in (2,3,5,7,11,13,17,19,23,29,31,37):
        x=pow(a,d,n)
        if x in (1,n-1):
            continue
        for _ in range(s-1):
            x=x*x%n
            if x==n-1:
                break
        else:
            return False
    return True


def divisor(n):
    for p in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n%p==0:
            return p
    c=1
    while True:
        x=y=2
        while True:
            x=(x*x+c)%n
            y=(y*y+c)%n
            y=(y*y+c)%n
            g=gcd(abs(x-y),n)
            if g!=1:
                break
        if g!=n:
            return g
        c+=1


@lru_cache(None)
def leaf_factors(n):
    if n==1:
        return ()
    if probable(n):
        return (n,)
    d=divisor(n)
    return leaf_factors(d)+leaf_factors(n//d)


@lru_cache(None)
def certify_prime(n):
    if n==2:
        return True
    factors=leaf_factors(n-1)
    assert prod(factors)==n-1
    for p in set(factors):
        assert certify_prime(p)
        # Fermat and gcd conditions force every prime divisor of n to be 1 mod n-1 after all factors are checked.
        if not any(pow(a,n-1,n)==1 and gcd(pow(a,(n-1)//p,n)-1,n)==1
                   for a in range(2,min(500,n))):
            raise ArithmeticError(('missing primality witness',n,p))
    return True


def verify_witness(small,large):
    primes=sorted(small+large)
    assert len(primes)==len(set(primes))
    assert all(certify_prime(p) for p in primes)
    used={31}
    for q in primes:
        shifted=q+1
        for b in (2,R,W):
            while shifted%b==0:
                shifted//=b
        for p in primes:
            if shifted%p==0:
                assert p not in used
                used.add(p)
                shifted//=p
        assert shifted==1
    return len(set(primes)-used)


def find_witnesses():
    rows=sorted(projections(False))
    deps=graph({R,W})
    out=[]
    for row in rows:
        data=[(c,u,r) for c,u,r in supports(row,deps) if r<2]
        pool=sorted(set.union(*(u for c,u,r in data)))
        bits={p:1<<i for i,p in enumerate(pool)}
        fixed,recs=starts(pool,None)
        recs.sort(key=lambda e:e[2])
        best=None
        for c,u,r in sorted(data,key=lambda t:-t[2]):
            free=sum(bits[p] for p in u)
            selected=[]
            for mask,_,q in recs:
                if mask&free==mask and r.numerator < q*(2*r.denominator-r.numerator):
                    r*=F(q+1,q)
                    selected.append(q)
                    free ^= mask
            if best is None or r>best[0]:
                best=(r,sorted(c),selected,free.bit_count()+len(selected))
            if 1-r/2<F(1,10**19):
                break
        ratio,small,large,heads=best
        assert verify_witness(small,large)==heads
        assert heads >= 1 and ratio/(2-ratio)>Y
        assert 0 < 1-ratio/2 < F(7,10**19)
        print('witness',row,'floor_10^24',int((1-ratio/2)*10**24),'heads',heads,
              'extra_above_X',large,'extra_X_but_above_split',[v for v in small if v>10**8],flush=True)
        out.append(best)
    return out

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    find_witnesses()

