# Gaps between Lucas terms whose sum or difference is a fixed power

Viktor Vincze (@vick33), with Codex, December 2026.

Fix an integer \(p\ge2\) and a sign \(\sigma\in\{-1,1\}\). Suppose
\[
 L_i+\sigma L_j=m^p,\qquad i>j\ge0,\qquad m\ge1,\qquad d=i-j .
\]
When \(p\mid i\) there is an effective upper bound \(d=O_p(\sqrt i)\). The square case at \(j=0\) is the family \(L_{2u}+(-1)^u L_0=L_u^2\), which is excluded from that bound. After excluding this same family, every infinite family of solutions for a fixed \(p\) has \(d=o(i)\), and \(d\gg_p\log i\) for sufficiently large \(i\). Rational \(abc\) would imply finiteness for each fixed exponent after removing the displayed family.

The square bound has an explicit constant and a Lean formalization. The fixed-exponent argument below uses conventional proofs, including the normalized Subspace Theorem and the effective hyperelliptic bound. Şiar and Keskin give the stronger exact classification for same-parity squares and twice squares. [Kernel-checked square case](https://github.com/vick33/open-math-agents/blob/b484f06fb96379baee9cadfe26a0f9ec625cf4ff/reductions/oeis-a221471.R2.lean), [Explicit square argument](https://github.com/vick33/open-math-agents/blob/f059f4cd30a71b90e3d9612f479fceb709e6bb76/scratch/a221471-gap-bounds/A221471EvenUpperEffectiveGap.md), [Şiar–Keskin, *On perfect powers which are sum or difference of two Lucas numbers*](https://mat76.mat.uni-miskolc.hu/mnotes/article/2852)

## The elementary bound for \(p\mid i\)

Write \(\alpha=(1+\sqrt5)/2\), \(\beta=-1/\alpha\). For \(p=2\) use the explicit argument cited above. For \(p\ge3\), write \(i=pu\), set \(t=\alpha^{-d}\), and rationalize the difference of the positive \(p\)-th roots to obtain
\[
 m=\alpha^u(1+\sigma t)^{1/p}+E,\qquad
 |E|\le 2^p\alpha^{-2u}.
\]
Indeed the difference in the radicands is \(\beta^{pu}+\sigma\beta^j\), of absolute value at most \(2\). The model root is at least \(\alpha^u/2\), and the factorization of \(m^p-Y^p\) for that model root \(Y\) has a factor following \(m-Y\) of at least \(Y^{p-1}\). If \(d\le u\), then \(j=pu-d\ge u\), so the sharper bound \(|E|\le 2^p t^2\) also holds.

Let \(c_h=\sigma^h\binom{1/p}{h}\) and \(A_h=|c_h|\). Thus \(A_0=1>A_1=1/p\), and for \(h\ge1\)
\[
 \frac{A_{h+1}}{A_h}=\frac{h-1/p}{h+1}\in[1/4,1).
\]
Put \(B=p\,\mathrm{rad}(p)\). The denominator of \(c_h\) divides \(B^h\). To see this, write \(\binom{1/p}{h}\) with numerator \(\prod_{a=0}^{h-1}(1-pa)\) and denominator \(p^h h!\). For a prime \(q\nmid p\), each block of \(q^b\) consecutive values of \(a\) has one factor divisible by \(q^b\). Summing over \(b\ge1\) accounts for \(v_q(h!)\). For \(q\mid p\), the numerator is a unit at \(q\), and \(v_q(h!)\le h/(q-1)\le h\).

Write \(u=kd+r\), \(0\le r<d\), \(D=B^{k+1}\), \(R=C(k+1)\), with \(C\) a positive integer depending on \(p\). The binomial series is absolutely convergent and gives
\[
 m=\sum_{h\ge0} c_h\alpha^{u-hd}+E .
\]
We will exclude \(d\ge K(k+1)\) for a sufficiently large effective \(K\) depending on \(p\). Choose \(C\) large in terms of \(p,B\), then \(K>(p+2)C\) large in terms of \(p,B,C\). In the estimates below these choices make \(D\alpha^{-R}\), \(D^2\alpha^{-d+2R}\), \(D^2t\), and \(D\alpha^{-d/p}\) smaller than any specified positive constants depending on \(p\), uniformly in \(k\). This follows by writing each bound as a fixed base less than one raised to \(k+1\).

### Remainders close to an endpoint

If \(0<r\le R\) or \(0<d-r\le R\), take \(\ell=k\) in the first case and \(\ell=k+1\) in the second. Put \(e=u-\ell d\), so \(0<|e|\le R\), and round the preceding terms to Lucas numbers:
\[
 Q=\sum_{h<\ell}c_h L_{u-hd}.
\]
Both the omitted conjugate sum and the analytic tail beyond \(\ell\) are bounded by \(\alpha^{-d+|e|}/(1-t)\). For \(k\ge1\) the perturbation \(E\) is \(O_p(t^2)\). With \(k=0\) the first endpoint case is impossible, since \(d\le pu\le pR\) there. In the second endpoint case with \(k=0\), \(u=d-|e|\), so \(|E|=O_p(\alpha^{-2u})=O_p(\alpha^{-d+|e|})\). Thus in every remaining endpoint case,
\[
 |m-Q-c_\ell\alpha^e|\ll_p\alpha^{-d+|e|}.
\]
For \(K\) large this is less than 1. The expression multiplied by \(D\) is a nonzero algebraic integer in \(\mathbb Z[\alpha]\). The conjugates of \(\alpha^e\) have distinct magnitudes, and the coefficient \(Dc_\ell\) is a nonzero integer. The other conjugate of the scaled expression has absolute value at most \(3D\alpha^{|e|}\), using \(|m-Q|\le 1+A_\ell\alpha^e\). Its nonzero integer norm gives a lower bound \(1/(3D^2\alpha^{|e|})\) for the unscaled expression. This contradicts the smallness of \(D^2\alpha^{-d+2R}\).

For \(r=0\), necessarily \(k\ge1\). Take \(Q=\sum_{h<k}c_h L_{u-hd}+c_k\). Then \(DQ\) is integral and \(|m-Q|\ll_p t<1/D\). The two leading contributions to \(m-Q\) are \(\bigl(c_{k+1}-(-1)^d c_{k-1}\bigr)t\). Their magnitudes are unequal by strict decrease of \(A_h\), and the leading coefficient has absolute value at least \(1/D\). The remaining error is \(O_p(t^2)\), so \(m-Q\) is nonzero. This contradicts the lattice spacing \(1/D\).

### Interior remainders

If \(R<r<d-R\), take \(Q=\sum_{h\le k}c_hL_{u-hd}\). The conjugate rounding, analytic tail and perturbation give \(|m-Q|\ll_p\alpha^{-R}<1/D\). For the perturbation in the case \(k=0\) use \(u=r>R\). The leading magnitudes in \(m-Q\) are
\[
 A=A_k\alpha^{-r},\qquad B'=A_{k+1}\alpha^{r-d},\qquad
 B'/A=(A_{k+1}/A_k)\alpha^{2r-d}.
\]
For a constant \(c_p>0\) the magnitude of the signed sum of these leading terms is at least \(c_p\max(A,B')/D\). It suffices to bound the absolute difference. For \(k\ge1\), if \(2r-d\le-1\) the ratio is at most \(\alpha^{-1}\), and if \(2r-d\ge3\) it is at least \(\alpha^3/4>1\). If \(2r-d=0\), its distance from 1 is at least \(1/(k+1)\ge1/D\). For \(2r-d=1,2\), equality with 1 is impossible by irrationality of the corresponding power of \(\alpha\). The coefficient ratios increase to 1 with \(k\), so there is an effective uniform separation from 1 in these two cases. For \(k=0\) the ratio is \(\alpha^{2r-d}/p\), which stays bounded away from 1 over the integer exponents by the same irrationality and by its limits 0 and infinity. Each of these separations also bounds the difference relative to \(\max(A,B')\).

The preceding conjugate terms are at most \(2Dt A\), since \(A_k\ge1/D\), and the subsequent analytic terms are at most \(2t B'\). The perturbation is at most \(2^pDt A\) for \(k\ge1\), because \(t\le\alpha^{-r}\le DA\). For \(k=0\) its bound is \(2^p A\alpha^{-u}\le 2^p A\alpha^{-d/p}\). The smallness of \(D^2 t\) and \(D\alpha^{-d/p}\) makes the total remainder smaller than \(c_p\max(A,B')/D\). Hence \(m-Q\) is nonzero, again contradicting its size and lattice spacing.

This proves \(d<K(k+1)\le K(u/d+1)\), and therefore \(d<K/2+\sqrt{K^2/4+Ki/p}\). All constants in this argument can be selected using rational bounds and finitely many exact inequalities involving the quadratic unit.

## Sublinear gaps when \(p\nmid i\)

Here the normalized Subspace Theorem argument is the same as for the Fibonacci companion, with a different leading coefficient. If infinitely many solutions have \(d\ge\delta i>0\), take a fixed residue \(a=i\bmod p\) with \(0<a<p\), fixed index parities, and \(i\to\infty\). Put \(u=(i-a)/p\) and \(\lambda=\alpha^{a/p}\). Binet's formula writes the model root as
\[
 m=\lambda\alpha^u(1+z)^{1/p},\qquad
 z=\sigma\alpha^{-d}+(-1)^i\alpha^{-2i}+\sigma(-1)^j\alpha^{-(i+j)} .
\]
A fixed Taylor truncation of degree \(h\) with \((h+1)\delta>2/p\) gives \(\lambda\sum_\nu a_\nu\alpha^{e_\nu}\) with error \(E=O(\alpha^{i/p-(h+1)\delta i})\). Fixing an infinite subfamily allows exponent differences to be constant or to diverge with fixed sign. Merge terms with constant differences and omit resulting zero coefficients. The remaining coefficients \(a_\nu\) lie in \(F=\mathbb Q(\alpha)\), and the leading power is \(\alpha^u\) with coefficient 1.

Apply the normalized Subspace Theorem over the splitting field \(K\) of \(X^p-\alpha^a\) over \(F\) to \(x=(m,(\alpha^{e_\nu})_\nu)\). The power coordinates are units and \(H(x)\le\alpha^{O(i)}\). At each archimedean place above the dominant embedding of \(F\), multiply the coefficient \(\lambda\) in the approximation form by the appropriate \(p\)-th root of unity to make its image equal to the specified positive \(\lambda\). This is available in \(K\). Use coordinate forms at the other places. The total normalized weight over the dominant embedding is \(1/2\), so the product of the form values is \((m|E|)^{1/2}\), exponentially small in \(i\). The theorem produces an exact fixed linear relation on an infinite subfamily. Its coefficient of \(m\) is nonzero by exponent dominance. Solving for \(m\), averaging over \(\mathrm{Gal}(K/F)\), and comparing leading terms implies \(\lambda\in F\). [Detailed normalized forms in the Fibonacci companion](https://github.com/vick33/open-math-agents/blob/899243d753dc5c38782f311efdbdb1b1261c25/scratch/fibonacci-power-gaps/FibonacciPerfectPowerGaps.md), [Nair–Kumar–Rout, Theorem 2.1](https://arxiv.org/abs/2506.02898)

Yet \(\lambda^p=\alpha^a\) makes \(\lambda\) an algebraic integer, and its rational norm, if \(\lambda\in F\), is \(1\) or \(-1\). Also \(1<\lambda<\alpha\). In the norm \(1\) case its trace \(\lambda+\lambda^{-1}\) is strictly between \(2\) and \(\sqrt5\). In the norm \(-1\) case the trace \(\lambda-\lambda^{-1}\) is strictly between \(0\) and \(1\). There is no integer trace in either interval. This contradiction proves the sublinear bound with ineffective thresholds for the nonzero residues of \(i\bmod p\).

## Lower bounds and conditional finiteness

Set \(F_n=(\alpha^n-\beta^n)/\sqrt5\) and \(C=4(-1)^j(1+(-1)^d+\sigma L_d)\). The quadratic norm identity gives
\[
 m^{2p}-5(F_i+\sigma F_j)^2=C .
\]
Here \(C\ne0\) for \(d>0\), and \(|C|\ll\alpha^d\). The polynomial \(X^{2p}-C\) has simple roots and degree at least four. The effective hyperelliptic height bound in \(m^{2p}-C=5(F_i+\sigma F_j)^2\) gives \(\log m\ll_p\exp(O_p(d))\). Since \(L_i+\sigma L_j\gg\alpha^i\) for large \(i\), this implies \(d\gg_p\log i\). [Bérczes–Evertse–Győry, *Effective results for hyper- and superelliptic equations over number fields*, Theorem 2.2](https://arxiv.org/abs/1301.7168)

Under rational \(abc\), divide the sum relation by its common gcd, which is at most \(|C|\). The largest normalized term is \(\gg\alpha^{2i-d}\); the radical of the product is \(O(\alpha^{(1+1/p)i+d})\) using \(m=O(\alpha^{i/p})\). As in the Fibonacci companion this forces \(\liminf d/i\ge(1-1/p)/2\) in an infinite family. The sublinear upper bound excludes such a family once the elementary square family at \(j=0\) is removed.

