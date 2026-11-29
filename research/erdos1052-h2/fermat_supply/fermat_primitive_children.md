# The first children of the primitive layer carry logarithmic mass

Assume the direct Fermat branch at exterior supply $H=2$ as in [the primitive-layer proof](fermat_direct_donor_layer.md). Put $D=2^{v_2(f)}$, $W=w^D$ and $W+1=2zQ$. The prime factors $P$ of $Q$ are distinct actual simple roots. Fix a finite set of primes $T$ containing $2,R,w$. Fix a positive integer $N$ and restrict to candidates with exactly $N$ such roots. Let $V$ be the product of the distinct simple children of these roots outside $T$. Along any sequence with $a\to\infty$,
$$
\liminf\frac{\log V}{\log Q}\ \ge\ 2^{1-N}.
$$
In particular, if there is one root, its children outside any fixed finite set carry asymptotically its full logarithmic size. If there are two roots, their immediate children carry at least half the logarithmic size of the layer. No bound on the exponents of either fixed odd base is assumed.

Write $P_i+1=c_i B_i$ where $c_i$ is supported on $T$ and $B_i$ is the product of the children outside $T$. The direct row and the binary row exhaust the exterior $z$ supply, so $z$ cannot divide these shifts. Unique ownership in the candidate implies the $B_i$ are squarefree and pairwise coprime. Expand
$$
 W+1=2z\prod_{i=1}^N(c_i B_i-1)
$$
as a signed sum equal to zero, retaining all labeled terms. Choose an inclusion-minimal zero subsum containing the term $1$. All terms from the expansion are multiples of $z$, and $W\equiv-1\pmod z$, so this subsum must also contain $W$. It has no proper zero subsum, since a proper zero subsum omitting $1$ could be removed. Its integer coordinates are primitive since one is $1$, and their height is at least $W$.

Every term from the expansion contains a single factor $2z$. Every prime in $V$ occurs to exponent one in at most $2^{N-1}$ terms because it belongs to a single $B_i$. Thus the product of all outside-$T$ parts in the minimal subsum is at most $z^{2^N}V^{2^{N-1}}$. Evertse's Corollary 1 for each possible length, with its finite exceptions absorbed into a constant depending on $N,T,\epsilon$, gives
$$
 W^{1-\epsilon}\ll_{N,T,\epsilon} z^{2^N}V^{2^{N-1}}.
$$
Since $\log z=o(\log W)$ and $\log Q\sim\log W$, division and then $\epsilon\downarrow0$ gives the claim. Here $\log z=o(\log W)$ already follows from the elementary quadratic order bound. The result does not give a uniform positive fraction when $N$ grows with the candidate. [J.-H. Evertse, Corollary 1](https://www.numdam.org/item/CM_1984__53_2_225_0.pdf#page=4)

## Removing individual vertices anywhere in the primitive forest

In the full forest of those roots and their simple descendants, delete any fixed number $K$ of vertices. Then the sum of logarithms of all remaining vertices is at least $2^{-K}\log Q-o_K(\log Q)$. In particular no sequence escaping to infinite $a$ can have a bounded number of vertices in this particular forest.

For the proof, list the vertices increasingly and put $x_i=\log p_i$ and $S_j=\sum_{i\le j}x_i$. The cut retaining all vertices of prime at least $p_i$ includes every retained vertex's ancestors. Thus $L=(W+1)\prod_{\rm retained}(1+1/p)$ is an integer. Cancelling each retained incoming prime against its actual row leaves only the base factors, the single $z$, and the distinct boundary primes of the cut. Its part outside $T$ is at most $z\exp(S_{i-1})$. The number of simple vertices is at most $a+1$ by the binary budget. Their abundance product is at most two, as they belong to a unitary perfect candidate. Telescoping the product minus one therefore gives $0<\delta=L-W\ll(a+1)W/p_i$.

Set $d=\gcd(W,L)$ and apply the same corollary to the primitive positive relation $L/d=W/d+\delta/d$. Its outside product is at most $z\exp(S_{i-1})\delta/d$, because $W$ is supported on $T$. Its height is at least $W/d$. Hence for each fixed $\epsilon>0$,
$$
 x_i\le S_{i-1}+\epsilon\log W+O_{T,\epsilon}(\log z+\log(a+1)).
$$
The estimate holds for all indices with the same constants, so $S_i\le2S_{i-1}+o(\log W)$ with uniform error. Since $S_m\ge\log Q$ at the final index $m$, iterating backwards $K$ times proves the estimate after deletion of the $K$ largest vertices. Deleting any other $K$ leaves at least as much. If $m<K$, the same recurrence from zero gives a contradiction on an unbounded sequence. These are paper proofs.
