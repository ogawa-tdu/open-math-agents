# A single cyclotomic layer near the top of a prime power

This paper argument concerns the same fixed odd bases and the same partitions of simple forests as [the divisor-interval reduction](owners_upper_layers.md). An actual candidate has $a=16m$, $m$ odd. Put $A=16d$, $u=16e$ where $e\mid d\mid m$ and $e<d$. Then
$$
  M=(2^A+1)/(2^u+1)
$$
is a product of distinct simple primes. The selected forest consists of these terminal primes and all simple-prime descendants of those terminals. Every vertex has the equation $p+1=c\prod r$ over its simple children, with $c$ an even positive integer supported on the fixed finite set $S=\{2,3967,22531,65537\}$.

**Lemma.** Suppose along a sequence $u\to\infty$ the selected forest has a partition into at most $K$ singletons and constant-cofactor unary runs, where $K$ is fixed. Then, on a subsequence, the forest contains a leaf equal to the Mersenne prime $2^{u+1}-1$. In particular $u+1$ is prime on that subsequence.

We give the proof with all lengths and coefficients allowed to depend on the sample. Here $A/u$ is an odd integer at least three, so $A-u$ tends to infinity. Pass to a subsequence with $u,A,A-u$ strictly increasing, with fixed contracted forest and fixed types of the at most $K$ pieces. For each piece extract a further subsequence on which the finite list of its coefficient's $S$-valuations and its length (one at a singleton) are each constant or strictly increasing. This uses the infinite monotone-subsequence property of natural numbers a finite number of times. In particular for any two samples in order, later data is componentwise at least the earlier data. A subtree's actual output prime is likewise constant or strictly increasing: each singleton is strictly increasing in each input, and repeated application of $x\mapsto cx-1$ to a prime input $x\ge3$ is strictly increasing in $x,c$ and length. A childless singleton outputs $c-1$.

For each run write $U=c^\ell$ (its $\ell$ output vertices are all unary, and its bottom input is the prime output of a child piece). Compress by the formula $U x-(U-1)/(c-1)$. Clearing the product of all $c-1$ as usual and expanding the forest identity gives a bounded number of labeled signed integral $S$-units. Select an infinite subsequence with one fixed partition into minimal zero subsums and fixed projective ratios in every subsum, using the Evertse–Schlickewei–Schmidt theorem as in the divisor-interval note. No test of residues on the coefficients is needed here.

Write $\Omega(y)=\sum_{p\in S}v_p(y)$. Compare two members of the same subsequence, writing primes for later data and writing $y(T)=yT^{\Omega(y')-\Omega(y)}$ for each corresponding positive monomial. This assignment is multiplicative. All terms of each minimal relation have the same exponent of $T$ by the fixed ratios, so the forest identity is an identity in $\mathbb Q(T)$ after applying this substitution to its defining monomials. Every substituted denominator $c(T)-1$ is nonzero since $c\ge2$. In particular the product of the resulting terminal functions is
$$
 \frac{1+2^A T^{A'-A}}{1+2^u T^{u'-u}}.
$$
Its leading coefficient at infinity is $2^{A-u}$. The degree at infinity of a nonzero rational function is the degree of its numerator minus that of its denominator, and its leading coefficient is the ratio of leading coefficients.

We check recursively that a subtree whose data is fixed has a constant function equal to its actual output prime, whereas a variable subtree has positive degree and positive integral leading coefficient. A subtree is called variable if one of its original piece parameters varies in the extracted sequence. At a variable singleton the product $c(T)\prod r(T)$ has positive degree, so subtracting 1 leaves its leading coefficient $c\prod\operatorname{lc}(r)$ unchanged. Here all variable coefficient monomials have positive degree by componentwise monotonicity.

At a run use
$$
 U(T)\left(x(T)-\frac1{c(T)-1}\right)+\frac1{c(T)-1}.
$$
If $c$ varies, $1/(c(T)-1)$ tends to zero at infinity; the leading coefficient of the expression is $U\operatorname{lc}(x)$ and its degree is positive. If $c$ is fixed and $x$ varies, its positive degree gives the same conclusion. If both $c$ and the subtree at $x$ are fixed, the length cannot increase unboundedly. Indeed $p=cx-1$ is a fixed prime, and the affine map $t\mapsto ct-1$ is a permutation modulo $p$. Starting at the residue of its first output $p$, within at most $p$ more steps the iteration returns to $0$ modulo $p$. All later outputs exceed $p$ and must be primes. Thus the length is bounded and was chosen constant. This proves the recursion and covers the only possible exceptional case.

It follows that the leading coefficient of the terminal product is the product of $c$ or $c^\ell$ over its variable pieces, multiplied by the actual output primes of all maximal fixed subtrees, including fixed terminals. These are positive integers, so the leading coefficient $2^{A-u}$ rules out every fixed subtree, whose output would be odd and greater than one. It also forces every $c$ to be a power of two. Thus for the earlier member of each pair
$$
   \prod_{p\in V}c_p=2^{A-u},\qquad
   \prod_{p\in V}(1+1/p)=2^{A-u}/M=(1+2^{-u})/(1+2^{-A}).
$$
The second identity follows by cancellation of the forest edges. Every selected prime $p$ satisfies $p>2^u$, since its own factor $1+1/p$ is at most this product, which is strictly less than $1+2^{-u}$. A leaf is $2^h-1$ for some $h>u$. Primality forces $h$ to be prime and hence odd as $u\ge16$. The leaf exponents are distinct because all simple vertices are distinct globally.

The leading-coefficient calculation also excludes an infinite bounded-piece sequence with $u$ fixed and $A\to\infty$. Repeat the same extraction with $u'=u$ and $A'>A$. The leading coefficient of the terminal product is then $2^A/(1+2^u)$. The forest recursion just proved makes it a positive integer, whereas the displayed fraction has odd denominator $1+2^u>1$ coprime to its numerator. Any bounded sequence of $u$ values has a constant subsequence.

Assign each vertex to one descendant leaf (a leaf to itself). For a vertex $p$ and any child $r$, $p-1\ge2(r-1)$. All vertices assigned to one leaf lie along its unique ancestor path, with at most one vertex at each distance. Therefore
$$
 \sum_{p\in V}1/p < \sum_{\text{leaves }2^h-1}\frac2{2^h-2}.
$$
If there is no leaf exponent $u+1$, all the distinct odd exponents are among $u+3,u+5,\ldots$. Write $z=2^{-u}$. The last sum is at most
$$
 \frac{2\cdot 2^{-(u+3)}}{1-2^{-(u+2)}}\sum_{i\ge0}4^{-i}
 =\frac{z}{3(1-z/4)}<z/2 .
$$
But $\sum 1/p\ge \log\prod(1+1/p)=\log(1+z)-\log(1+2^{-A})\ge z/(1+z)-z^3>z/2$ as $u\ge16$ and $A\ge3u$. This contradiction proves the lemma.

**Single-layer theorem.** For each $m>1$ choose a largest exact prime-power divisor $q^k$ and one index $0\le j<k$ as follows.

- For $q\ne17$ let $j$ be the largest multiple of 16 at most $k-1$.
- For $q=17$, take the largest odd $j\le k-1$ if available, and take $j=0$ for $k=1$.

Use only the forest of the prime factors of $\Phi_{2q^{j+1}}(65536)=(2^{16q^{j+1}}+1)/(2^{16q^j}+1)$. If this single forest has a partition into at most $K$ pieces in the sense above, there is a uniform bound on $a$ over this fixed pair. This is a conditional reduction; the bound on the number of pieces is open.

In fact any unbounded counterexample sequence would have $q^k\to\infty$ after extraction. If $q$ tends to infinity, the divisor-interval corollary bounds $q=d/e$ and gives a contradiction. Otherwise extract a fixed $q$ with $k\to\infty$. Then $j\to\infty$ and $u=16q^j\to\infty$. Our lemma forces $16q^j+1$ to be prime on a subsequence. For fixed $q\ne17$, $j$ is a positive multiple of 16, so $17$ divides $16q^j+1$ by Fermat's little theorem, and the number exceeds 17. For $q=17$, odd $j$ makes $16q^j+1$ a multiple of three exceeding three. This is impossible. The selected layer has index between $\max(1,k-15)$ and $k$, inclusive.
