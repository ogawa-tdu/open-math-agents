# A square threshold for all H2 candidates and 44 excluded binary layers

Write the binary exponent as \(a=v_2(n)=2^t m\), with \(m\) odd. The [Lean file](FermatLayerCuts.lean) starts from the full candidate set of [PR 55857](https://github.com/lefttosolve2/open-math-agents/pull/55857). Its theorem `h2_iff_remaining_layers` relates the result to the original H2 proposition. All bounds below concern genuine candidates satisfying those hypotheses.

## The criterion for arbitrary indices

Suppose \(t\ge2\) and put \(L_t=2^{t+2}+1\). If \(u\) is an odd divisor of \(2n\), is coprime to five, is one modulo three, and \(u<L_t^2\), then **every divisor of \(u\) is one modulo three**. This applies to composite test divisors as well.

Indeed \(F_t=2^{2^t}+1\) divides the binary shift and hence \(2n\). It is two modulo both three and five and is odd. It has a prime divisor two modulo three, different from five. The classified support permits only the exceptional repeated prime \(z\) there. Every prime factor of \(F_t\) is one modulo \(2^{t+2}\), so \(z\ge L_t\). If some \(d\mid u\) were two modulo three, its complement \(u/d\) would also be two modulo three. Each would have to contain \(z\). This gives \(z^2\mid u\), a contradiction. The intrinsic threshold \(z^2\) is sharp for this divisor statement: \(z^2\mid n\), while its divisor \(z\) is two modulo three.

Every divisor \(1<P<L_t^2\) of \(F_t\) is prime, since all its prime factors are at least \(L_t\). When \(P>44089\) and \(P\equiv1\pmod3\), it is simple by the H2 classification. Its half-shift \(u=(P+1)/2\) is odd, one modulo three and coprime to five: \(P\equiv1\pmod4\), and the simple prime five is already consumed by \(19+1\). Moreover \(u\mid 2n\). Thus a single divisor of \(u\) equal to two modulo three excludes the entire index \(t\). Other tests use a forbidden small prime or a simple prime already consumed. Two distinct Fermat divisors in the size range above five and two modulo three also exclude their index, since both would equal \(z\).

## Certified indices

The 44 distinct values excluded by `candidate_excludes_layer` are

    52 63 64 66 72 77 86 90 96 99 118
    122 132 142 146 150 164 166 195 201 205 207
    226 251 256 267 268 274 275 284 286 287 299
    334 375 416 417 425 431 517 544 569 667 692

Each exclusion covers every odd positive multiplier, with no upper bound on the multiplier. At \(t=72\), take \(P=76432329\cdot2^{74}+1\). Repeated squaring verifies \(P\mid F_{72}\). The integer \(129803\equiv2\pmod3\) divides \((P+1)/2\), which contradicts the criterion. Its primality is immaterial. At \(t=207\), the divisor \(P=3\cdot2^{209}+1\) instead has \(7\mid P+1\); seven has already been consumed by \(223+1\). At \(t=77,284\) the witnesses are pairs of distinct divisors two modulo three.

The factor candidates come from the [FermatSearch table](https://www.fermatsearch.org/factors/faclist.php). Lean verifies their divisibility by modular squaring, proves their required primality from the size bound, checks the small arithmetic tests and links every row to H2. The list is a set of proved exclusions. It is not a classification of all other indices.

## The remaining uniform bound

Two separate problems remain: the odd multiplier may grow at one fixed surviving index, and the index itself may grow. Even a finite bound for the multiplier at each individual index would not settle the second problem.

For any fixed odd modulus \(M\) and any nonnegative \(j\), take \(m=1+2j\varphi(M)\). Euler's theorem gives

\[
  2^{2^t m}+1\equiv F_t\pmod M .
\]

The file proves this as `binary_residue_progression`. At \(t=4\) the permitted seed is \(F_4=65537\). Any finite set of tests on the residues of the binary shift alone gives the same results for that seed and an unbounded sequence of odd multipliers (take a common odd modulus). This does not produce actual candidates. To separate these multiples one needs, for instance, the prime factors newly introduced by \((2^{16m}+1)/65537\), or information from the other rows of the unitary product. Counting these new factors by their orders gives a bound on the exceptional exponents across all layers. A separate argument gives a uniform exponent bound on a subfamily of each fixed layer. [Proofs and size hypotheses](primitive_children.md) The global H2 bound is still open in this work.
