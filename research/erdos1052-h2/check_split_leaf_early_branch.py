"""Exact first-return sieve for the common-trunk bound in SplitLeafEarlyBranch.md."""

R = 3967
BASES = (15391, 15619, 16651, 17029, 17839, 18121)


def state(b, s, m, t, prime):
    level = 7 if b == R else 5
    a = 1 << t
    return pow(2, a, prime), pow(b, m * s * (a >> level), prime), (s * a) % (prime - 1)


def advance(values, prime):
    x, y, e = values
    return x * x % prime, y * y % prime, (2 * e) % (prime - 1)


def residues(values, k, p):
    x, y, e = values
    z = (x + 1) % p
    leaf = (2 * y * pow(z, k, p) - 1) % p
    N = (1 + pow(z, e, p)) * ((p + 1) // 2) % p
    return z, leaf, (leaf + N) % p


def shapes():
    for w in BASES:
        for s, ms in ((1, (2, 4, 6, 8, 10)), (2, (2, 4)), (4, (2,))):
            for m in ms:
                yield R, w, s, m
    yield 15391, R, 1, 2


def main():
    # Each key is (b, c, g/a, m, k, residue of t, first return).
    # N+P=P(V+1), so a zero in the third component forces V+1=0
    # modulo the witness prime whenever P is nonzero there.
    certificate = {
        (3967, 15391, 1, 8, 2, 53, 108): (31, "other shift"),
        (3967, 15619, 1, 10, 2, 179, 612): (7, "other shift"),
        (3967, 18121, 1, 2, 4, 0, 60): (7, "other shift"),
        (15391, 3967, 1, 2, 2, 586, 660): (7, "leaf"),
    }
    hits = set()
    attempts = 0
    for b, c, s, m in shapes():
        cap = 10 if b == R and m * s == 2 else 4 if b == R and m * s == 4 else 2
        start = state(b, s, m, 16, c)
        orbit = []
        current = start
        seen = set()
        while current not in seen:
            seen.add(current)
            orbit.append(current)
            current = advance(current, c)
        assert current == start
        for k in range(2, cap + 1, 2):
            attempts += 1
            for t, values in enumerate(orbit, 16):
                z, _, allocated = residues(values, k, c)
                if not z or allocated:
                    continue
                key = b, c, s, m, k, t % len(orbit), len(orbit)
                p, reason = certificate[key]
                start_p = state(b, s, m, t, p)
                assert state(b, s, m, t + len(orbit), p) == start_p
                z_p, leaf, shifted = residues(start_p, k, p)
                assert z_p
                if reason == "leaf":
                    assert leaf == 0
                else:
                    assert leaf and shifted == 0
                hits.add(key)
    assert attempts == 85 and hits == set(certificate)
    print(f"{attempts} exact-label cases, {len(hits)} opposite-base hits, 0 survivors")
    for key in sorted(hits):
        print(key, certificate[key])


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O so every assertion is checked.")
    main()
