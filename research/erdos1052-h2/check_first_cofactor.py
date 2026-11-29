"""An external first-cofactor sieve for the H=2 exterior Fermat path.
Run python3 check_first_cofactor.py from this package.
"""
from math import isqrt
from pathlib import Path
import re

W = (15391, 15619, 16651, 17029, 17839, 18121)
R = 3967
X = 100000
# Each tuple gives c, p and 2^(2^225) mod p.
OBSTRUCTIONS = (
    (4, 13, 9), (16, 23, 12), (64, 11, 4), (256, 97, 35),
    (892, 7, 4), (1024, 107, 99), (2428, 5, 1), (3568, 5, 1),
    (4096, 29, 24), (9712, 7, 4),
    (14272, 17, 1), (15868, 5, 1), (16384, 13, 9), (31732, 19, 9),
    (32764, 13, 9), (38848, 5, 1), (57088, 5, 1), (61564, 23, 12), (62476, 157, 46),
    (63472, 7, 4), (65524, 13, 9), (65536, 11, 4),
    (66604, 97, 35), (71356, 31, 4), (77692, 13, 9),
    (61276, 151, 4), (61396, 17, 1), (62644, 181, 170), (63964, 13, 9),
    (64996, 29, 24), (66076, 7, 4), (66916, 7, 4),
)

def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))

def odd_factors(n):
    while n % 2 == 0:
        n //= 2
    factors = []
    d = 3
    while d*d <= n:
        while n % d == 0:
            factors.append(d)
            n //= d
        d += 2
    if n > 1:
        factors.append(n)
    return factors

def small_support():
    # The exact H2 branch forbids 433, 991, 1213, 1783 and restricts support
    # below 152. Above 5, every simple prime is 1 mod 3 (5+1 already owns 3).
    # Neither w nor z can enter p+1 for p<=25000, since 2w>=30584 and z>25000.
    # The shifts of the fixed small sources already own 3,5,7,19,31.
    simple = {223, 607}
    for p in range(152, X//4 + 1):
        if p == R or p in {433, 991, 1213, 1783} or p % 3 != 1 or not prime(p):
            continue
        fs = odd_factors(p + 1)
        if all(f == R or (f in simple and fs.count(f) == 1) for f in fs):
            simple.add(p)
    return simple

def candidates(odd):
    return {4**j * u for u in ({1} | odd) for j in range(1, 10)
            if 4**j * u <= X}

def verify():
    for c,p,x in OBSTRUCTIONS:
        assert prime(p) and x == pow(2, 1<<225, p)
        assert pow(x, 1<<780, p) == x and c*(x+1) % p == 1
        assert p < 2**20  # much smaller than the actual q
    # On this subprogression even the two remaining necessary values fail.
    assert (31425-225) % 780 == 0 and 248820 % 780 == 0
    for c, p, x in ((68116, 727, 297), (72484, 827, 404)):
        assert prime(p) and pow(2, 1<<31425, p) == x
        assert pow(x, 1<<248820, p) == x and c*(x+1) % p == 1
    print("t=31425+248820k: no first cofactor <= 100000 in any of the six rows")
    excluded = {c for c,_,_ in OBSTRUCTIONS}
    simple = small_support()
    assert sorted(simple) == [223,607,7933,8191,16381,19423]
    # No compulsory owners of 607,8191 are assumed: both are left available.
    eligible = simple | {R}
    assert min(eligible) == 223 and 4*223**2 > X and 16*15292 > X
    assert candidates(eligible) <= excluded
    print("All w>=15292: surviving c0<=100000 must be 4*w.")
    small_w = (15319,15349,15391,15619,15661,15991,16249,16519,16651,16729)
    source = Path(__file__).with_name("Erdos1052_H2_Finite.lean").read_text(encoding="utf-8")
    catalogs = re.findall(r"^def survivors : List ℕ := \[([0-9, ]+)\]$", source, re.MULTILINE)
    assert len(catalogs) == 1
    ws = tuple(map(int, catalogs[0].split(",")))
    assert len(ws) == len(set(ws)) == 125
    assert tuple(sorted(w for w in ws if w < 17029)) == small_w
    assert all(4*w in excluded for w in small_w)
    print("With the archived 125-value classification: c0>=68116.")
    for w in W:
        left = sorted(candidates(eligible | {w}) - excluded)
        expected = [4*w] if w in (17029,18121) else []
        assert left == expected
        print(f"w={w}: first cofactors <= {X} surviving necessary conditions: {left}")
    assert excluded <= set.union(*(candidates(eligible | {w}) for w in W + small_w))

if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    verify()
