"""Verify the s=3 mixed-exponent certificate with Python's standard library.

Run next to the Lean classification and mixed_exponent_s3.json, or pass the path
to Erdos1052_H2_Finite.lean as the single argument. No factorization searches
or external primality tests are used by this checker.
"""

from collections import Counter
import json
from math import gcd, prod
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
SMALL_SIMPLE = {3, 5, 7, 19, 31, 223, 607, 7933, 8191, 16381, 19423}
FIXED_OWNER = {3: 5, 5: 19, 7: 223, 19: 607, 31: 3967}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def verified_primes(certificates):
    known = {2}
    for p, base, factors in certificates:
        require(p > 2 and p not in known and 1 < base < p, f"invalid Lucas row for {p}")
        require(len({q for q, _ in factors}) == len(factors), f"repeated factor at {p}")
        require(all(q in known and e > 0 for q, e in factors), f"unproved factor at {p}")
        require(prod(q**e for q, e in factors) == p - 1, f"incomplete factorization at {p}")
        require(pow(base, p - 1, p) == 1, f"Fermat test failed for {p}")
        for q, _ in factors:
            require(gcd(pow(base, (p - 1) // q, p) - 1, p) == 1, f"Lucas test failed at {p}, {q}")
        known.add(p)
    return known


def cannot_be_seed(p):
    return p < 15292 or p % 3 != 2 or p % 32 != 1


def check_case(w, reason, path, extra, primes):
    require(len(path) >= 2 and path[0] == w, f"invalid path for {w}")
    row = w**8 + 1
    for i, p in enumerate(path[1:], 1):
        require(p in primes and p not in {2, 3967, w}, f"invalid prime label {p} at {w}")
        require(row % p == 0, f"false edge {path[i - 1]} to {p}")
        if i < len(path) - 1:
            require(cannot_be_seed(p), f"descent through a possible exceptional seed {p}")
            row = p + 1
    p = path[-1]
    if reason == "odd inert valuation":
        require(not extra and len(path) == 2 and p > 5 and p % 3 == 2,
                f"invalid inert obstruction at {p}")
        component = (w**8 + 1) // 2
        require(component % 3 == 1 and component % 5 != 0 and component % (p*p) != 0,
                f"invalid component or multiplicity at {p}")
        return
    require(cannot_be_seed(p), f"obstruction can be the seed {p}")
    if reason == "nonseed residue":
        require(not extra and p > 5 and p % 3 == 2, f"wrong residue at {p}")
    elif reason == "small":
        require(not extra and p < 30582 and p not in SMALL_SIMPLE, f"allowed small prime {p}")
    elif reason == "owner":
        owner = FIXED_OWNER.get(p)
        require(owner is not None and extra == [[owner, p]] and owner != path[-2],
                f"invalid owner collision for {p}")
    else:
        raise ValueError(f"unknown obstruction type {reason}")


def main():
    inputs = json.loads((HERE / "mixed_exponent_s3.json").read_text(encoding="utf-8"))
    source = Path(sys.argv[1]) if len(sys.argv) > 1 else HERE / "Erdos1052_H2_Finite.lean"
    declaration = re.search(r"def survivors : List ℕ :=\s*\[([0-9,\s]+)\]",
                            source.read_text(encoding="utf-8"))
    require(declaration is not None, "classification declaration missing")
    candidates = [int(a) for a in declaration[1].split(",")]
    require(len(candidates) == len(set(candidates)) == 125, "unexpected classified list")
    cases = inputs["cases"]
    require([case[0] for case in cases] == candidates, "incomplete classification coverage")
    primes = verified_primes(inputs["lucas"])
    counts = Counter()
    depths = Counter()
    for w, reason, path, *extra in cases:
        check_case(w, reason, path, extra, primes)
        counts[reason] += 1
        depths[len(path) - 1] += 1
    print(f"{len(cases)} classified values rejected; {len(primes) - 1} Lucas certificates")
    print(f"Reasons: {dict(sorted(counts.items()))}")
    print(f"Chain lengths: {dict(sorted(depths.items()))}")


if __name__ == "__main__":
    main()
