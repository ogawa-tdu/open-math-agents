"""Exact finite checks of the cyclotomic component identities and size bound."""
from math import gcd, prod

cases = 0
for z in (5, 11, 17, 23):
    for s in (2, 4, 8):
        x = z**s
        components = {1: x + 1}
        for d in range(3, 102, 2):
            proper = [e for e in range(1, d, 2) if d % e == 0]
            previous = prod(components[e] for e in proper)
            c, remainder = divmod(x**d + 1, previous)
            assert remainder == 0 and c > 1
            components[d] = c
            degree = s * sum(gcd(j, d) == 1 for j in range(1, d + 1))
            assert degree % 2 == 0 and c % (z - 1) == 1
            assert c < z**degree + z**(degree - 1) - 1
            cases += 1
print(f"Verified {cases} odd-index cyclotomic components with exact integers.")
