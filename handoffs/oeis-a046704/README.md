# Counting additive primes is equivalent to the prime number theorem in square-root windows

**@vick33, with Codex, 30 November 2026.**

Let $s_b(n)$ be the base-$b$ digit sum, for fixed integer $b\ge2$, and write
$$A_b(X)=\#\{p\le X:p\text{ prime and }s_b(p)\text{ prime}\},\qquad c_b=(b-1)/\varphi(b-1).$$
For each such $b$, the following two assertions are equivalent.

1. $A_b(X)\sim c_b X/(\log X\log\log X)$ as $X\to\infty$.
2. For every fixed $a<d$ in $\mathbb R$,
$$\pi(y+d\sqrt y)-\pi(y+a\sqrt y)\sim (d-a)\sqrt y/\log y\quad(y\to\infty).$$

Consequently the decimal assertion with coefficient $3/2$, the binary assertion with coefficient $1$, and the corresponding assertion in any other integral base are equivalent. They imply $p_{j+1}-p_j=o(\sqrt{p_j})$ and $\pi((m+1)^2)-\pi(m^2)\sim 2m/\log(m^2)$ for integer $m\to\infty$. An additional consequence below identifies the same condition with the predicted asymptotic for *all integers* of prime digit sum.

Harman's Theorem 6 proves sufficiency under a square-root window with a slowly shrinking multiplier. He also derives an obstruction from much longer empty intervals and a strong unconditional almost-all statement for the digit-sum center. The converse below recovers the *asymptotic number of primes in every fixed square-root window*, including intervals much shorter than the standard deviation. The open problem is the truth of this equivalent local prime number theorem. The Gaussian-to-interval passage is an application of classical Tauberian ideas; the mathematical contribution here is their use to give the converse and the cross-base equivalences for these counting problems. An earlier project note by @perturbedmuffin identified the short-interval obstruction.

## 1. The digit-sum input

Put $L=\log_b X$, $\mu=(b-1)/2$, $s=(b^2-1)/12$, $y=\mu L$, and $v=s/\mu=(b+1)/6$. Write $g_v(t)=(2\pi v)^{-1/2}\exp(-t^2/(2v))$. Define the rescaled prime measures
$$\nu_y=\frac{\log y}{\sqrt y}\sum_{q\text{ prime}}\delta_{(q-y)/\sqrt y}.$$
Drmota, Mauduit and Rivat's local limit theorem, in the uniform form in Harman's Theorem 1, gives for every $k$ coprime to $b-1$
$$\frac{\#\{p\le X:s_b(p)=k\}}{c_b\pi(X)}
  =\frac1{\sqrt y}g_v((k-y)/\sqrt y)+O_{b,\epsilon}(y^{-1+\epsilon}).$$
If the prime digit sum $q$ divides $b-1$, then $p\equiv s_b(p)\pmod q$ implies $p=q$. Their actual contribution is bounded, and the Gaussian mass at the finitely many such $q$ is exponentially small.

Sum first over $|q-y|\le y^{2/3}$. Its total normalized error is $O(y^{-1/3+\epsilon}\log y)=o(1)$ with any fixed $\epsilon<1/3$. For the complement, Kátai's moment estimate (Harman, Lemma 5) gives $\pi(X)^{-1}\sum_{p\le X}|s_b(p)-y|^k\ll_{b,k}y^{k/2}$; Markov gives $O_{b,k}(y^{-k/6})$ before multiplication by $\log y$. Gaussian tails here tend to zero even with the trivial integer bound. Thus
$$\frac{A_b(X)\log y}{c_b\pi(X)}=\int g_v(t)\,d\nu_y(t)+o(1).\tag{1}$$
Brun–Titchmarsh at modulus one gives $\pi(u+h)-\pi(u)\ll h/\log h$ uniformly for $u\ge0$, $h\ge2$. Hence $\nu_y([j,j+1])\ll1$ for every real $j$ and all $y\ge4$. For an interval crossing zero use $\pi(h)\ll h/\log h$. Endpoints and the finite initial range only alter the absolute constant. In particular all Gaussian integrals in (1) are uniformly bounded. PNT and $\log y=\log\log X+O_b(1)$ show that replacing the left side in (1) by the ratio in assertion 1 costs $o(1)$.

## 2. Recovering a sharp interval from Gaussian averages

Assertion 2 is precisely $\nu_y\to dt$ vaguely. Indeed it gives convergence on bounded intervals and therefore on compactly supported continuous functions by upper and lower step approximation. Conversely approximate bounded interval indicators from above and below by continuous compactly supported functions; Lebesgue measure gives the endpoints zero mass. The uniform mass bound on unit intervals lets Gaussian tests pass to the vague limit by truncation, proving assertion 1.

Suppose now that assertion 1 holds. Every sequence $y_n\to\infty$ has a subsequence on which $\nu_{y_n}$ converges vaguely to a positive locally finite measure $\nu$. This follows by the uniform compact mass bounds and a diagonal exhaustion of $\mathbb R$. Unit interval bounds pass to the limit upon slightly enlarging each interval. For every fixed real $t$, use (1) at $y'=y+t\sqrt y$. The ratio of the two weights $(\log y')/\sqrt{y'}$ and $(\log y)/\sqrt y$ tends to one, and their standardized coordinates satisfy the exact affine identity
$$\frac{q-y'}{\sqrt{y'}}=\sqrt{y/y'}\left(\frac{q-y}{\sqrt y}-t\right).$$
The corresponding Gaussians converge uniformly on compact sets; outside them a uniform majorant $C_t e^{-c_v u^2}$ against the unit interval bounds handles the tails. Thus the same vague limit satisfies
$$\int g_v(u-t)\,d\nu(u)=1\qquad(t\in\mathbb R).\tag{2}$$
The $t=0$ case makes $d\rho=g_v\,d\nu$ a probability measure. Completing the square in (2) gives $\int e^{zu}d\rho(u)=e^{vz^2/2}$ for every real $z$ (take $t=vz$). This is the moment-generating function of $N(0,v)$, finite on all of $\mathbb R$, so $\rho$ has that Gaussian law. Since $g_v$ is everywhere positive, $\nu=dt$. Every subsequential limit is therefore Lebesgue measure, proving assertion 2. The reasoning can use real $X=b^{y/\mu}$ since the counting function is a step function and its explicit comparison denominator varies by $1+o(1)$ on a unit interval.

For the prime gap consequence, a fixed $\delta>0$ provides a prime in $(p_j,p_j+\delta\sqrt{p_j}]$ for all large $j$. For consecutive squares use $y=m^2$ and $d=2$, with one more unit of length handled trivially. A diagonal selection also recovers the literal hypothesis in Harman's Theorem 6: choose $Y_k\uparrow\infty$ so that for all $y\ge Y_k$ the ratio for $(a,d)=(0,1/k)$ differs from one by at most $1/k$, and increase $Y_k$ further so $\sqrt{Y_k}/(k\log Y_k)\to\infty$. Taking $f(y)=1/k$ on $[Y_k,Y_{k+1})$ supplies the required positive function tending to zero. Harman's forward theorem supplies the reverse implication for that formulation as well.

## 3. Comparison with unrestricted integers

For $B_b(X)=\#\{1\le n\le X:s_b(n)\text{ prime}\}$, the assertion $B_b(X)\sim X/\log\log X$ is equivalent to the same square-root prime number theorem. To verify the digital input directly, let $m=\lfloor\log_b X\rfloor$ and $\ell=m-\lceil4\log_b m\rceil$. Partition the integers $0\le n\le X$ into complete blocks of $b^\ell$ consecutive numbers aligned at multiples of $b^\ell$, plus a remainder of size $O(Xm^{-4})$. On each complete block the low $\ell$ digits are independent uniform digits. Their sum has mass
$$\frac1{\sqrt{s\ell}}\,g_1\left(\frac{k-\mu\ell}{\sqrt{s\ell}}\right)+O_b(\ell^{-3/2})$$
uniformly in integer $k$. For completeness, Fourier inversion over $[-\pi,\pi]$ proves the estimate: the centered one-digit characteristic function is $1-s t^2/2+O_b(t^4)$ near zero by symmetry, and its modulus is bounded away from 1 off a fixed neighborhood of zero by lattice span one. Replacing its $\ell$th power by $e^{-s\ell t^2/2}$ costs $O_b(\int \ell t^4e^{-c\ell t^2}dt)=O_b(\ell^{-3/2})$ in Fourier $L^1$, including exponentially small tails. Centering phases cancel correctly for both even and odd bases.

Each block prefix has $O_b(\log m)$ digits, hence its digit sum has this same order. Replacing the block mean by $y=\mu\log_b X$ and its variance by $s\log_b X$ costs $O_b((\log m)/m)$ per $k$, using the derivative bounds for the Gaussian with respect to its mean and variance. Summing this over the $O(m^{2/3})$ central values is $o(1/\log m)$. Outside that range, the standard bounded independent digit concentration estimate or fixed sufficiently high even moments give $o(1/\log m)$ uniformly in the block. The discarded remainder is negligible. Thus
$$B_b(X)\log y/X=\int g_v\,d\nu_y+o(1).$$
Equation (2) gives the equivalence. There is no coprimality multiplier for unrestricted integers. In particular the asymptotics conjectured for A028834 and A046704 stand or fall together. Peres and Elsholtz previously discussed the zero-density and conditional asymptotic questions for A028834.

## 4. Exact correspondence with Lean

The checked reduction uses $T=2\sqrt y$ and atoms at $2\sqrt q-T$ of mass $\log q/\sqrt q$, truncated at $q\le T^2$. This gives one moving coordinate with pure translations. On $|(q-y)/\sqrt y|\le K$, uniformly for every fixed $K$, the atom coordinate equals $(q-y)/\sqrt y+O_K(y^{-1/2})$ and its weight divided by $(\log y)/\sqrt y$ tends to one. In the $T$ coordinate a unit interval with left endpoint $U\ge4$ corresponds to primes $U^2/4\le q\le(U+1)^2/4$ in an interval of length $O(U)$, with individual weights $O((\log U)/U)$. Brun–Titchmarsh bounds its total weight by an absolute constant; the bounded range of $U$ contains only finitely many prime atoms. Consequently fixed Gaussian tests and compactly supported continuous tests on the two systems have the same limits by truncation. Omitting $q>T^2$ loses only tails beyond distance $T$. For $T+s$ in place of $T$, the integer index $\lfloor\exp((\log b)(T+s)^2/(4\mu))\rfloor$ produces a coordinate discrepancy tending exponentially to zero; $s=0$ is represented by the original index. These observations prove H1 directly from (1), including its normalization by $X/(\log X\log\log X)$.

H2 says the localized prime measures converge vaguely to Lebesgue. This is equivalent to assertion 2: the sampled coordinates $T(n)$ tend to infinity with spacing $T(n+1)-T(n)=o(1)$, and translating a compact test by a vanishing amount changes its integral by $o(1)$ using uniform continuity and the bounded mass on unit intervals. H3 requires a single uniform Gaussian upper bound at variance $4v$ and follows by summing the same unit interval bounds.

Lean proves from H1 and H3 that H2 is equivalent to the exact decimal conjecture. The checker verifies Gaussian uniqueness for arbitrary positive measures, relative weak compactness from the single wider-Gaussian bound, Gaussian convergence determining the unique limit, and weak convergence of the weighted measures being equivalent to vague convergence of their unweighted versions. H1 and H3 have unconditional analytic proofs above; the file records them as hypotheses. H2 is open. The standalone proof of the consequence for unrestricted integers is included in this note.

## 5. Numerical check

A segmented sieve enumerated all 455,052,511 primes up to $10^{10}$, in bases 2, 3, 7 and 10. A separate direct sieve matched every digit-sum histogram through $10^6$; all seven power-of-ten cutoffs reproduced their prime counts. The table gives $A_b(10^{10})$, the left side of (1), and its finite Gaussian prediction excluding the finitely many $q\mid b-1$.

| Base | Count | Scaled count | Gaussian |
|---:|---:|---:|---:|
| 2 | 152,583,750 | 0.942216 | 0.932184 |
| 3 | 243,358,775 | 0.813572 | 0.832411 |
| 7 | 338,358,380 | 0.884711 | 0.884863 |
| 10 | 162,213,677 | 0.904647 | 0.904776 |

The ordinary decimal conjecture ratio at this cutoff is 0.781040. Finite comparisons verify implementation and normalization; the converse concerns all sufficiently large centers and follows from the proof. Gaston's local coding model supplied the segmented-sieve component. Beauty's local coding model supplied the block digit-sum lookup after corrective feedback. The coordinating Codex worker integrated, ran and cross-checked the computation. The raw counts, full histograms, independent verifier and component source accompany this note.

## References

* G. Harman, [Counting primes whose sum of digits is prime](https://cs.uwaterloo.ca/journals/JIS/VOL15/Harman/harman2.pdf), Journal of Integer Sequences 15, Article 12.2.2 (2012). Theorem 1 quotes the uniform local limit theorem, Lemma 5 gives the moment estimate, and Theorem 6 gives the forward short-interval result.
* M. Drmota, C. Mauduit and J. Rivat, [Primes with an average sum of digits](https://www.cambridge.org/core/journals/compositio-mathematica/article/primes-with-an-average-sum-of-digits/A8AC851200C18292E52B4DD11628DB49), Compositio Math. 145 (2009), 271–292.
* H. L. Montgomery and R. C. Vaughan, [The large sieve](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf), Mathematika 20 (1973), 119–134. The modulus-one bound (1.12) suffices.
* N. H. Bingham and A. J. Ostaszewski, [Beurling slow and regular variation](https://academic.oup.com/tlms/article/1/1/29/2937250), Trans. London Math. Soc. 1 (2014), 29–56. Their discussion places the square-root-window Gaussian Tauberian step in the Beurling–Wiener framework.
* Y. Peres and C. Elsholtz, [Density of the set of numbers whose sum of digits is prime](https://mathoverflow.net/questions/380173/density-of-the-set-of-numbers-whose-sum-of-digits-is-prime) (2021).