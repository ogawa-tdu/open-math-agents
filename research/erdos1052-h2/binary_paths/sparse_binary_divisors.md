# Sparse signed binary representations of proper divisors at a prime exponent parameter

Let $q$ be an odd prime and $N=2^{16q}+1$. For *every* positive odd divisor $1<D<N$, suppose
\[
            D=\sum_{j=1}^s c_j2^{t_j},\qquad C=\sum_j |c_j|,
\]
with nonzero integer coefficients $c_j$ and nonnegative integer exponents $t_j$. Equal exponents may first be combined. Since $D$ is odd some exponent is zero. The size nor any common parametrization of the remaining exponents is restricted. For every integer $b\ge2$ such that $b^{s-1}<q$, one has the elementary estimate
\[
             \log_2 D\le 16 b^{s-1}\log_2 C +32q/b.                         \tag{1}
\]
In particular $\log D\ll_{s,C}q^{1-1/s}$ for fixed $s,C$ with $s\ge2$. For every fixed $0<\eta<1$, any proper divisor $D\ge 2^{16\eta q}$ must have at least $c_\eta\log q$ summands in *every* signed binary representation with coefficients $\pm1$ (for large $q$). Equivalently, it cannot have only a bounded number of separate binary digit blocks, even if their lengths and gaps vary independently. The results are effective and do not use distribution theorems for primes.

## Proof

Choose integers $1\le h\le b^{s-1}$, $l_j\ge0$ and $v_j$ with
\[
 ht_j=q l_j+v_j,\qquad |v_j|\le q/b.
\]
For this simultaneous approximation, place the first $b^{s-1}+1$ multiples of the vector $(t_j\bmod q)$, omitting one zero coordinate, in the $b^{s-1}$ equal boxes of the torus. Subtract two entries in one box, keeping the positive difference in their indices. Choose the nearest multiple of $q$ to $ht_j$; it is nonnegative. For the zero coordinate take $l_j=v_j=0$. Since $h<q$, in $q=hL+i$ with $0\le i<h$ we have $\gcd(i,h)=1$, including $h=1,i=0$. Put $d_j=t_j-l_jL=(l_ji+v_j)/h$ and form
\[
 G(Y)=2^{16i}Y^{16h}+1,\qquad H(Y)=\sum_j c_j 2^{d_j}Y^{l_j}.
\]
These polynomials have coefficients in $\mathbb Z[1/2]$, with $G(2^L)=N$ and $H(2^L)=D$.

The polynomial $G$ is irreducible over $\mathbb Q$. In the binomial criterion applied to $Y^{16h}-(-2^{-16i})$, the rational number $-2^{-16i}$ is negative, so is not a square. For each odd prime $p\mid h$ its 2-adic valuation $-16i$ is not divisible by $p$. Finally that valuation is zero modulo four, so the number is not $-4$ times a rational fourth power. These exhaust the reducibility possibilities. [Vahlen–Capelli criterion, Theorem 1](https://arxiv.org/abs/2006.03787)

Moreover $G$ does not divide $H$. Otherwise the quotient belongs to $\mathbb Z[1/2][Y]$ by division, since the leading coefficient of $G$ is a unit there. Evaluation would put $D/N$ in $\mathbb Z[1/2]$, whereas $N/D$ is an odd integer strictly greater than one. The resultant is therefore nonzero. The resultant identity in $\mathbb Z[1/2][Y]$ shows that $\operatorname{Res}(G,H)$ is divisible by $D$ in $\mathbb Z[1/2]$ upon evaluating at $2^L$. So is
\[
 W=\prod_{G(y)=0}H(y)=\operatorname{Res}(G,H)/(2^{16i})^{\deg H},
\]
a nonzero dyadic rational (the constant-polynomial case obeys the same identity).

For every complex root $y$ of $G$ one has $|y|=2^{-i/h}$, hence each $|2^{d_j}y^{l_j}|=2^{v_j/h}$. Over $\overline{\mathbb Q}_2$ every root has $v_2(y)=-i/h$, so the corresponding 2-adic valuation of $2^{d_j}y^{l_j}$ is also $v_j/h$. The archimedean triangle inequality and the nonarchimedean one yield
\[
 |W|\le C^{16h} 2^{16\max_j v_j},\qquad v_2(W)\ge16\min_j v_j .
\]
Since $W$ is a nonzero dyadic rational divisible by the odd $D$, one has $D\le |W|2^{-v_2(W)}$. Combining the estimates gives (1). Removing powers of two here avoids a spurious term proportional to $i\deg H$.

For fixed $s,C$ choose $b=\lfloor q^{1/s}\rfloor$ for large $q$. For $D\ge2^{16\eta q}$, instead fix $b=\lceil4/\eta\rceil$. If $b^{s-1}\ge q$ there are already at least $1+\log_b q$ terms. Otherwise (1) gives $b^{s-1}\log_2 C\ge \eta q/2$. With signed unit coefficients $C=s$. If $s\ge\log q$ the lower bound follows immediately, and otherwise taking logarithms gives $s\ge (1-o(1))\log q/\log b$. Each run of consecutive ones in an ordinary binary expansion is the difference of two powers of two, so a macroscopic proper divisor has $\gg_\eta\log q$ such runs as well.

**Sparse multiples.** In fact replace the equality for $D$ by an arbitrary nonzero signed sum $A=\sum_j c_j2^{t_j}$ with $N\nmid A$, and put $D=\gcd(N,A)$. The same estimate holds for $D$. An overall common power of two may be removed to put $\min t_j=0$ without affecting this gcd. In the proof, $H(2^L)$ now equals the resulting $A$; divisibility $G\mid H$ would imply $N\mid A$ because $N$ is odd, whereas the resultant is divisible by $D$ for exactly the same reason as before. Thus a proper factor carrying a fixed positive fraction of $\log N$ cannot even have a sparse signed multiple unless that multiple is divisible by the entire $N$.

## Application and scope

In the fixed H2 branch with $m=q$, every direct simple terminal prime and every nonempty product of such terminals is a proper divisor of $N$ because the separate factor $65537$ remains. Thus (1) applies to the genuine root values, to any selected group of their trees, and to $M_q=N/65537$. For example, a direct root consuming a fixed positive fraction of $\log N$ must have $\gg_\eta\log q$ signed binary terms. This rules out descriptions with even a slowly growing number of independent dyadic contributions at any such terminal. It is a size restriction on the integer produced by actual routes, not by itself an upper bound on the number of routes or a finiteness result. A sequence with many smaller terminals is not excluded. These are paper results; no new Lean proof is claimed.

