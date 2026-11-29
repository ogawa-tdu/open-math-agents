"""Replay the residue and valuation certificates for two direct seed primes.

Python 3.8+, standard library only. The columns in ROWS are described in
TwoDirectOwners.md. A full first-return orbit is used for every reported index.
"""

from math import isqrt


# base, period modulo w, hit (t modulo period, z modulo w, order of z),
# order of 2 at an exceptional w, second precision (period, hit residue).
ROWS = (
    (15391, 108, None, None, None),
    (15619, 68, (0, 15618, 2), 274, (9316, 0)),
    (16651, 180, (0, 16650, 2), 16650, (33300, 0)),
    (17029, 14, (13, 7375, 4), 516, (3612, 3611)),
    (17839, 990, None, None, None),
    (18121, 15, None, None, None),
)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def prime(p):
    return p >= 2 and all(p % j for j in range(2, isqrt(p) + 1))


def exact_order(x, m, k):
    return pow(x, k, m) == 1 and all(
        pow(x, k // j, m) != 1 for j in range(2, k + 1) if k % j == 0 and prime(j)
    )


def orbit(w, mod):
    """Map t to x=2^(2^t) mod mod, and return one complete cycle."""
    x = pow(2, 2**16, mod)
    seen = {}
    hits = []
    t = 16
    dyadic_part = (w - 1) & -(w - 1)
    while x not in seen:
        seen[x] = t
        z = (x + 1) % mod
        if pow(z, dyadic_part, mod) == 1:
            hits.append((t, z))
        x = x * x % mod
        t += 1
    require(seen[x] == 16, ("unexpected preperiod", w, mod, seen[x]))
    return t - 16, hits


def main():
    require(prime(3967) and pow(2, 1983, 3967) == 1, "fixed base")
    for w, length, expected, order_two, lifted in ROWS:
        require(prime(w), ("nonprime base", w))
        period, hits = orbit(w, w)
        require(period == length, ("period", w))
        if expected is None:
            require(not hits, ("unexpected hit", w, hits))
            print(f"{w}: period {period}; no hit")
            continue
        residue, z, order_z = expected
        require([(i % period, y) for i, y in hits] == [(residue, z)], ("hits", w, hits))
        require(exact_order(z, w, order_z), ("order of z", w))
        require(exact_order(2, w, order_two), ("order of 2", w))
        require(pow(2, order_two // 2, w) == w - 1, ("half power", w))
        require((pow(2, order_two // 2, w*w) + 1) % (w*w) != 0, ("squared half power", w))
        period2, hits2 = orbit(w, w*w)
        require(period2 == lifted[0] and [i % period2 for i, _ in hits2] == [lifted[1]],
                ("lifted cycle", w, period2, hits2))
        print(f"{w}: t={residue} mod {period}, z={z} mod w, ord(z)={order_z}; "
              f"w^2 hit at t={lifted[1]} mod {period2}")


if __name__ == "__main__":
    main()
