# The thirteenth value for arithmetic-progression intersections

**Theorem.** Among distinct subsets of {1, …, 13} whose pairwise intersections are nonempty arithmetic progressions, the maximum family size is **82**. Singletons and two-element sets qualify as progressions. The upper bound is a computer-assisted proof.

Szabó's construction gives the lower bound. Zhanfu Yang previously verified the exact values through 12 and proved the corresponding upper bound for every family with a common point. This computation gives the unrestricted value at 13. [Yang's paper](https://arxiv.org/abs/2607.23004) · [Erdős problem 272](https://www.erdosproblems.com/272) · [OEIS A401861](https://oeis.org/A401861)

## Verification

Read the signed quadratic form and the case coverage in [the proof](PROOF.txt). To replay every finite calculation, run the following from this directory with Python 3.10+ and a C++20 compiler (GCC or Clang).

```sh
python verify.py
```

The program builds in a temporary directory, checks all 3,321 pairs of the lower-bound construction, and exhausts the upper-bound cases. It uses the Python and C++ standard libraries and performs no network requests. The environment variable `CXX` can specify the path to the compiler. Each stage exits with an error if any required check fails.

| File | Finite check |
|---|---|
| `verify_boundaries.py`, `star-certificate.json` | Construction and bounds for all 13 possible common points |
| `verify_pairs.cpp` | All 42 reflection classes of two-element members |
| `few_negatives.cpp` | The rank calculation and all cases with zero to three negative diagonal entries |
| `verify_four_negatives.cpp` | All compatible choices of four negative members |

The term *negative* refers to the sign of the integer quadratic form defined in the proof. The two C++ programs for negative members cover every family with minimum member size at least three. The source and the mathematical justification can be audited independently of the search that produced the result.

## Exhaustion counts

For exactly 0, 1, 2 and 3 negative members the verifier tries 53, 4,765, 76,954 and 205,438 compatible choices of forced members, respectively. For at least four negative members there are 26,831 compatible quartets. Independently completed two-anchor searches exclude 26,026 of them, and full searches exclude the remaining 805. The two-element-member part covers all 78 pairs up to reflection.

The argument and verification programs were prepared with Codex (GPT-6) for the Left to Solve submission by `ogawa-tdu`.
