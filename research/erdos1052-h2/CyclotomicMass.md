# Total size of the simple primes supplied by the 3967 terminal

**Paper result.** In the regular Fermat branch, suppose $R=3967$ is the actual terminal base, $R^e+1=dr$, and put $s=d/3968$. Assume the simple terminal $r>3968$, as on the extracted exterior path. Then
$$
 s\ge3966^{e-\varphi(e)-1}.
$$
If $B$ is the product of all distinct simple prime divisors of $s$, then
$$
 B\ge\frac{3966^{e-\varphi(e)-1}}{44089e}.
$$
All factors of $B$ are simple primes of the candidate outside both the main path and the seed tree. These inequalities hold at any path length.

Factor $R^e+1$ into $C_t=\Phi_{2t}(R)$ for $t\mid e$, since $e$ is odd. The factor at $t=1$ is exactly $3968$. Choose $j\mid e$ with $r\mid C_j$. The size of $r$ gives $j>1$. Hence $\prod_{1<t\mid e,\,t\ne j} C_t$ divides $s$. Each $C_t\ge3966^{\varphi(t)}$, by multiplying $|R-\zeta|\ge R-1$ over the primitive $2t$-th roots. Since $\sum_{t\mid e}\varphi(t)=e$ and $j\mid e$ implies $\varphi(j)\mid\varphi(e)$, the total exponent in the product bound is at least $e-1-\varphi(e)$.

The integer $s$ divides $(R^e+1)/3968$, which is odd and coprime to 31 by the alternating sum, since $31\nmid e$. It is coprime to $R$, and the Fermat seed $z>3968$ cannot divide it: on the multiplicative group of order $2^a$ the map taking an odd $e$-th power is bijective, so $R^e=-1$ modulo $z$ would imply $R=-1$. Every prime divisor of $s$ is therefore simple except possibly the repeated base $w$. A simple prime occurs once since the odd part of the terminal row divides $n$. This gives $B=s/w^{v_w(s)}$.

If $w\mid R^e+1$, put $m=\operatorname{ord}_w(-R)$. Then $m\mid e$ and $m\mid w-1$. In particular $m$ is odd, coprime to $186$, and $R^m=-1$ modulo $w$. If $w^2\mid R^m+1$, the kernel-checked theorem `mixed_R_square_forces_exponent` would imply $w\mid m$, a contradiction. Thus $v_w(R^m+1)=1$. Applying odd-prime lifting of the exponent to $(R^m)^{e/m}+1$ yields $v_w(R^e+1)=1+v_w(e)$. Consequently $w^{v_w(s)}\le w e\le44089e$ also when $w\nmid R^e+1$, proving the second estimate.

For $e$ prime the first bound reduces to $s\ge1$. If $e$ is composite with least prime divisor $\ell$, then $e-\varphi(e)\ge e/\ell\ge\sqrt e$. Whenever a fixed prime divides $e$, the lower bound for $\log B$ grows at least linearly with $e$ for all sufficiently large such $e$. Converting this size into a matching lower bound for the binary charges of descendant rows remains open.
