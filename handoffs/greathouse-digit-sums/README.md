# Prime ordinary digit sums inside the primes with prime cubic digit sum

Let \(S(n)=\sum d_i\) and \(T(n)=\sum d_i^3\) for the decimal digits of \(n\). Write \(D(X)=\#\{p\le X:T(p)\text{ prime}\}\) and \(J(X)=\#\{p\le X:S(p),T(p)\text{ both prime}\}\), with \(p\) prime throughout. Then
\[
 {J(X)\over D(X)}\ll {1\over\log\log X},\qquad
 {D(X)\over\pi(X)}\ll {1\over\log\log X}.
\]
In particular Charles R. Greathouse IV's 2010 conjecture holds. The complementary sequence A091365 has counting function \(D(X)(1+O(1/\log\log X))\) and is infinite.

The first limit is the conjecture in A091366. The second is the different statement in this checkout's original formalization. @minimumnz identified the discrepancy and submitted the corrected translation. @perturbedmuffin previously sketched a fixed-modulus sieve for the original formalization. Harman studied the single ordinary digit sum. The two-digit regrouping below permits arbitrary selection of cubic totals and controls both prime conditions simultaneously. [OEIS A091366](https://oeis.org/A091366/internal), [companion A091365](https://oeis.org/A091365), [corrected translation PR](https://github.com/lefttosolve2/open-math-agents/pull/151995), [Harman](https://pure.royalholloway.ac.uk/ws/files/4541685/sumofdigitsrev.pdf).

## The weighted prime estimates

Let \(e(u)=\exp(2\pi i u)\), let \(\|u\|\) denote distance to the nearest integer and set \(L=\log X\). Martin–Mauduit–Rivat's digital prime number theorem, Theorem 2, applies to a fixed base \(b\) and arbitrary real digit coefficients \(\alpha_0,\dots,\alpha_{b-1}\), normalized here by \(\alpha_0=0\). For the resulting additive digit weight \(F\), it gives
\[
 \left|\sum_{n\le X}\Lambda(n)e(F(n))\right|
 \ll_b L^4 X^{1-c_b\sigma_b},\quad
 \sigma_b=\min_{v\in\mathbb R}
 \sum_{0\le j<i<b}\|\alpha_i-\alpha_j-(i-j)v\|^2 .
\]
The constants are uniform in the coefficients. [Martin, Mauduit and Rivat, Théorème des nombres premiers pour les fonctions digitales, Theorem 2](https://www-lmpa.univ-littoral.fr/~martin/mmr11p1.pdf).

Fix \(d\) coprime to \(18\), \(1\le a<d\), and any real \(t\). Apply that result in base \(100\) to \(F=(a/d)S+tT\). The coefficients are
\(\alpha_{10u+w}=(a/d)(u+w)+t(u^3+w^3)\) for \(0\le u,w<10\), since a leading zero has weight zero. For any slope \(v\) put \(r_i=\alpha_i-iv\). Direct subtraction at digits \(1,2,10\) gives
\[
 26r_1-3r_2-2r_{10}=18a/d .
\]
The rational number on the right is at distance at least \(1/d\) from every integer, even if \((a,d)>1\). Subtract nearest integers from the three \(r_i\) and apply Cauchy–Schwarz. The three pairs with \(j=0\) give \(\sigma_{100}\ge 1/(689d^2)\), since \(26^2+3^2+2^2=689\). The formal companion proves this same bound for every choice of three integer approximants.

Discard prime powers at cost \(O(\sqrt X L^2)\) and apply partial summation to remove \(\log p\). For example take \(c>0\) small enough that the resulting exponent \(1-c/d^2\) is at least \(3/4\), and bound the partial-summation integral by a constant times \(L^4 X^{1-c/d^2}\). Uniformly in \(a,d,t\) this yields
\[
 \left|\sum_{p\le X}e((a/d)S(p)+tT(p))\right|
 \ll X L^4 \exp(-c L/d^2). \tag{1}
\]

Let \(\mathcal K\) be *any* set of permitted cubic totals, allowed to depend on \(X\), and let \(C_{\mathcal K}(X)=\{p\le X:T(p)\in\mathcal K\}\). There are at most \(1+729(1+\log_{10}X)\ll L\) different totals. Extract each prescribed total in (1) by integrating against \(e(-kt)\) on \([0,1]\), or equivalently use discrete Fourier inversion modulo any integer larger than all the totals. Orthogonality in the ordinary sum modulo \(d\) gives, uniformly in the mask and in \(r\),
\[
 \#\{p\in C_{\mathcal K}(X): S(p)\equiv r\bmod d\}
 = {|C_{\mathcal K}(X)|\over d}+O(X L^5 e^{-cL/d^2}). \tag{2}
\]
The \(a=0\) frequency contributes the main term exactly. For nonzero \(a\), summing and then dividing by \(d\) costs at most one copy of the uniform bound.

## Lower bound on the conditioning count

Martin–Mauduit–Rivat's local prime theorem (Theorem 1 with \(\beta=0\)) applies to the positive integral decimal weight \(g(j)=j^3\) since \(g(1)=1\). Its mean is \(\mu=405/2\), its variance is positive, and its characteristic modulus is \(d_g=\gcd(9,j^3-j:2\le j\le9)=3\). All \(j^3-j\) are divisible by 3, and \(2^3-2=6\). The theorem's Gaussian main term is
\[
 {3\,\#\{p\le x:p\equiv k\bmod 3\}\over
 \sqrt{2\pi\sigma_g^2\log_{10}x}}
 \exp\left(-{(k-\mu\log_{10}x)^2\over 2\sigma_g^2\log_{10}x}\right).
\]
Its error is \(O_\epsilon(\pi(x)/(\log x)^{1-\epsilon})\) for each fixed \(0<\epsilon<1/2\), uniformly in \(k\). The ordinary prime number theorem in the two reduced progressions modulo 3 therefore gives \(\#\{p\le x:T(p)=k\}\gg x/(\log x)^{3/2}\) when \(k=\mu\log_{10}x\) is an integer coprime to 3. [Martin, Mauduit and Rivat, Propriétés locales des chiffres des nombres premiers, Theorem 1](https://www-lmpa.univ-littoral.fr/~martin/mmrp3-v7.pdf).

Take \(q\) to be the largest prime at most \(y=\mu\log_{10} X\), set \(x=10^{q/\mu}\le X\), and use \(k=q\) in the preceding formula. By the prime number theorem \(y-q=o(y)\). This proves \(D(X)=X^{1-o(1)}\) for every \(X\to\infty\). It already dominates the error in (2) at every fixed \(d\). For the quantitative version, Baker–Harman–Pintz prove \(y-q\le y^{0.525}\) for all sufficiently large \(y\). Hence for some constant \(C\)
\[
 D(X)\ge X\exp(-C L^{0.53}). \tag{3}
\]
The smaller value \(x\) is chosen separately at each \(X\). This only uses a local central limit theorem at its mean. [Baker, Harman and Pintz, The difference between consecutive primes II, Theorem 1](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/BakerHarmanPintz.pdf).

## From residue classes to prime digit sums

For the unquantified conjecture, take \(\mathcal K\) to be the primes. Equations (2)–(3), or the PNT-only lower bound, show that every residue has limiting mass \(1/d\) conditional on membership in A091366, for every \(d\) coprime to \(18\). Such equidistribution forces the mass of each fixed finite set of values of \(S\) to tend to zero by choosing arbitrarily large moduli. For \(d\) the product of primes between 5 and \(z\), a prime value of \(S\) must either divide \(d\) or fall in one of the \(\varphi(d)\) reduced classes. Thus the upper limiting proportion is at most \(\varphi(d)/d\). Divergence of the prime reciprocal sum sends this product to zero as \(z\to\infty\). This step works for every nonnegative integer observable on every sequence of finite samples.

For the rate, take \(z=L^{0.09}\). The following elementary Selberg inequality makes the error bookkeeping explicit. Let a multiset of nonnegative integers of size \(V\) have multiples counts \(V/d+O(E)\) for each squarefree \(d\le z^2\) coprime to \(18\). Write \(\mathcal R=\{d\le z : d\text{ squarefree},\ (d,18)=1\}\) and \(G=\sum_{r\in\mathcal R}1/\varphi(r)\). The sifted count after removing divisibility by primes \(5\le p\le z\) is at most
\[
   V/G+O(z^4E).
\]
Indeed, for \(r\in\mathcal R\) set \(y_r=\mu_{\rm M}(r)/(\varphi(r)G)\), where \(\mu_{\rm M}\) is the Möbius function. Invert \(y_r=\sum_{r\mid d,\ d\in\mathcal R}\lambda_d/d\). This gives \(\lambda_1=1\) and \(|\lambda_d|\le d\), since \(\sum |y_r|=1\). For a survivor, \((\sum_{d\mid n,\ d\in\mathcal R}\lambda_d)^2=1\). Summing this square over the whole multiset introduces error \(O((\sum|\lambda_d|)^2E)=O(z^4E)\). Its main quadratic form is
\[
 \sum_{a,b\in\mathcal R}{\lambda_a\lambda_b\over [a,b]}
 =\sum_{r\in\mathcal R}\varphi(r)y_r^2=1/G
\]
by \(\sum_{r\mid(a,b)}\varphi(r)=(a,b)\). Finally \(G\ge\sum_{r\in\mathcal R}1/r\gg\log z\). For instance, integers coprime to 6 have density \(1/3\), and the number among them divisible by some \(j^2,\ j\ge5\), is at most \(z\sum_{j\ge5}j^{-2}\le z/4\). Partial summation gives the logarithm. This is Selberg's one-dimensional upper-bound sieve with a crude coefficient bound.

In (2) take \(V=D(X)\). For \(d\le z^2\le L^{0.20}\), (3) gives \(E/V\ll L^5\exp(C L^{0.53}-cL^{0.60})\). The exceptions with prime \(S\le z\) contribute \(X^{o(1)}\). Indeed, padding integers up to \(X\) to a common length \(m\le 1+\log_{10}X\), digit sum at most \(z\) allows at most \(\lfloor z\rfloor\) nonzero positions, and \(\sum_{j\le z}\binom mj9^j\le(10m)^{1+z}\). This proves \(J(X)\ll D(X)/\log\log X\).

The marginal bound has an even shorter proof. For the single weight \(T\), use MMR's digital prime theorem in base 10. For every \(v\), the two errors at digits 1 and 2 have linear combination \(r_2-2r_1=6a/d\) when the only phase is \((a/d)T\). Thus \(\sigma_{10}\gg 1/d^2\) for \((d,18)=1,\ 0<a<d\). Orthogonality gives multiples counts for \(T(p)\) with main term \(\pi(X)/d\) and error \(O(XL^4e^{-cL/d^2})\). Use the same sieve and note \(T(p)\ge S(p)\) for small exceptions. This proves \(D(X)\ll\pi(X)/\log\log X\) and consequently \(J(X)\ll\pi(X)/(\log\log X)^2\).

## Other bases and powers

The same argument proves both bounds for every fixed base \(b\ge3\) and every fixed integer digit exponent \(k\ge2\), with constants depending on \(b,k\). In base \(b^2\), the three residuals are \(r_1=t+u-v,\ r_2=2^kt+2u-2v,\ r_b=t+u-bv\), where \(u=a/d\). They satisfy
\[
 (b2^k-2)r_1-(b-1)r_2-(2^k-2)r_b=(b-1)(2^k-2)u.
\]
Omit the finitely many primes dividing the nonzero integer on the right's coefficient. The characteristic modulus for the local theorem is fixed, \(g(1)=1\), and \(q\) coprime to that modulus is automatic for large \(q\). In the sieve, fixed omitted primes have no effect on \(G\gg_{b,k}\log z\). For example the squarefree integers coprime to fixed \(B\) have positive density: by summing \(\sum_{j^2\mid n}\mu_{\rm M}(j)\) over \(n\le x\) coprime to \(B\), their count is \(x(\varphi(B)/B)\prod_{p\nmid B}(1-p^{-2})+O_B(\sqrt x)\). For base 2 the ordinary and powered digit sums coincide and the conditional proportion equals 1 whenever defined.

## Formal and computational scope

The Lean companion proves decimal regrouping for *any* zero-normalized natural digit weights, the quantitative three-frequency residual separation, a logarithmic bound for the cubic Fourier modulus, weighted Fourier inversion with arbitrary masks, the finite cyclic Weyl criterion, escape from bounded value sets, arbitrarily small totient proportions and the general prime sieve limit. The specialized theorem reduces the precise corrected ratio to joint prime exponential-sum estimates with an error negligible relative to the conditioning count. MMR's theorems, the prime number theorem in progressions and Baker–Harman–Pintz enter through the written proof. The formal theorems do not assert these literature inputs.

Two independent prime sieves and digit evaluators on Gaston and Beauty agreed through \(10^{11}\). Among 4,118,054,813 primes, 806,972,518 have prime cubic sum and 560,597,234 satisfy both properties, a conditional percentage of 69.4691853%. At \(10^{10}\) the counts were 90,195,923 and 64,480,267. Both implementations reproduced 893 out of the first 1,000 A091366 terms through 38,653. The coordinator ran this computation; Gaston's model-contributed digit tables and sieve helpers are credited in the accompanying source. The large observed finite percentages are compatible with slow convergence of the proved limit.
