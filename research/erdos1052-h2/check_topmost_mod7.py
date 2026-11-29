"""Finite residues in the last step of the topmost-donor proof.

The reduction to these two classes and the exclusions outside the two tested
polynomials are in SeedAntichainParity.md.
"""

for a_mod_3 in (1, 2):
    z_mod_7 = (pow(2, a_mod_3, 7) + 1) % 7
    residues = tuple((2 * pow(z_mod_7, k, 7) - 1) % 7 for k in (2, 4))
    expected = {1: (3, (3, 0)), 2: (5, (0, 3))}
    assert (z_mod_7, residues) == expected[a_mod_3]
    print(f"a mod 3 = {a_mod_3}, z mod 7 = {z_mod_7}, residues = {residues}")
