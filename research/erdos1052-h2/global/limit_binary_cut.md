# The cut at the binary prime power

This paper argument uses the three repeated odd bases of a classified H2 candidate and applies for every exterior supply and forest shape. It relates supply already spent by the low odd rows to the total binary valuation of all high odd rows. Let $a=v_2(n)\ge16$ and $B=2^a$. The odd row powers $x=p^{v_p(n)}$ split into those below and above $B$. Put
$$
s=\sum_{\substack{x>B\\x\ {\rm odd}}}v_2(x+1),\qquad
A=\prod_{\substack{b\ {\rm odd\ repeated}\\b^{v_b(n)}>B}}
       b^{\sum_{x<B,\ x\ {\rm odd}}v_b(x+1)}.
$$
If $P$ is the product of $1+1/x$ on the low odd rows, its reduced numerator is exactly $2^{a+1-s}A$. For simple primes $p>B$ one cannot have $p\mid x+1$ with an odd $x<B$. Every included simple prime can receive at most one copy from the included shifts; the exponent at an included repeated base can likewise never exceed the row exponent. Thus the only surviving odd numerator primes are the repeated bases whose row powers exceed $B$, with the exponents displayed in $A$. The binary valuation follows from $\prod(x+1)=2n$. The low odd rows include 3 and 5, so $a-s\ge1$.

Write $P=2^{a+1-s}A/D$ in lowest terms. Since $P<2$, the odd integer $D$ satisfies $D\ge2^{a-s}A+1$. On the other hand there are at most $s$ high odd rows and each has size strictly greater than $B$. Therefore
$$
1+\frac{2^s}{AB}\ \le\ \frac{2}{P}
  =(1+B^{-1})\prod_{x>B}(1+x^{-1})
  \le (1+B^{-1})^{s+1}.
$$
In particular
$$
2^s\le AB\bigl((1+B^{-1})^{s+1}-1\bigr)
    \le A(s+1)\exp((s+1)/B).
$$
The final inequality follows either by the mean-value theorem or the binomial theorem. It is uniform over all candidates. A uniform bound on $A$ implies a uniform bound on $s$, even with arbitrarily many low odd rows and no bound on the high row powers.

**Exact zero-supply consequence.** $A=1$ if and only if every odd component is below $B$. For the forward implication $s\le a-1$ and $a\ge16$ imply $\exp((s+1)/B)<4/3$. If $s\ge2$ this contradicts $2^s/(s+1)\ge4/3$. If $s=1$, there is exactly one high odd row $x=p^e$. Its own shift cannot consume $p$. Neither can a low odd row: if $e=1$ this follows from $p>B$, while if $e>1$ it follows from $A=1$. The entire valuation $e$ must be supplied by the binary shift, so $x\mid B+1$. As $x>B$, this forces $x=B+1$. If $e=1$, primality and the H2 property $z\mid B+1$ imply $x=z$, contradicting that $z$ is repeated. If $e>1$, $p^e-1=B$ is impossible: for odd $e>1$ the quotient $(p^e-1)/(p-1)$ is an odd integer greater than one; for even $e$, the two even factors $p^{e/2}-1$ and $p^{e/2}+1$ must be consecutive even powers of two, hence 2 and 4, giving only $B=8$. This also rules out $s=1$. Thus $s=0$ and no odd row is high. The reverse implication is immediate.

For a Fermat seed $z=B+1$, the high row $z^{v_z(n)}$ is always present. The base $z$ cannot divide any low odd shift, so $A$ then uses $3967$ or $w$ whose row power exceeds $B$ and which is spent by a low odd row. The abundance bound applies also to composite binary shifts; the binary-row cutoff alone leaves unrestricted the H2 candidates where all odd rows are small or $A$ can grow.


**Exactly one high repeated base.** Suppose $b^e$ is the unique repeated odd row power exceeding $B$. The previous result gives $A=b^j$ with $j=\sum_{x<B,\ x\ {\rm odd}}v_b(x+1)\ge1$. In particular some low odd row consumes $b$, so $2b\le x+1\le B$. The bound is quantitative:
$$
j\ \ge\ \frac{s\log 2-\log(s+1)-(s+1)/B}{\log b}.
$$
The left side is integral and can be rounded up. All high simple primes belong to the tree rooted at this one high repeated row: a simple $p>B$ must divide a shift, cannot divide $B+1$ (that would give the repeated Fermat prime $p=z$), and cannot divide a low odd shift. If its owner is again a simple prime $q$, then $q\ge2p-1>p$; forward iteration in the finite actual candidate reaches the sole high repeated row. In particular the Fermat case cannot have just one high repeated power.

