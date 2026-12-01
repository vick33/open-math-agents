# Local and logarithmic laws for consecutive prime averages and square roots of prime sums

Let \(p_n\) be the \(n\)-th prime, \(S_n=\sum_{i=1}^{n}p_i\), \(A_n=S_n/n\), and \(B_n=\sqrt{S_n}\). Write \(\mathbb T=\mathbb R/\mathbb Z\), \(e(t)=\exp(2\pi i t)\), and let Haar probability on \(\mathbb T\) be normalized length. These results concern the distribution of near-integer values for the two prime statistics. Exact integrality of \(A_n\) for infinitely many \(n\), the outstanding part of [A267084](https://oeis.org/A267084), remains open.

Cilleruelo and Luca proved density zero of the integer averages and separate equidistribution of \(A_n\) and \(B_n\) in initial segments. The following joint distribution, consecutive-block laws and quantitative long runs extend those conclusions. The original paper provides stronger quantitative bounds than density zero for the two individual exceptional sets. [Cilleruelo and Luca, *On the sum of the first n primes*, Theorems 1–4](https://matematicas.uam.es/~franciscojavier.cilleruelo/Papers/Sum%20of%20primes.pdf).

## The block laws

For \(x>1\) set
\[
 g(x)=\tfrac12(\log x+\log\log x)-\tfrac14,\qquad
 b(x)=\sqrt{\log x/2}.
\]
Suppose \(N\to\infty\) along a subsequence on which \((g(N),b(N))\bmod1\to(\theta,\phi)\). For \(n\) uniform on \(\{1,\ldots,N\}\), each fixed block \((A_{n+j},B_{n+j})_{0\le j<r}\bmod1\) converges in law to
\[
     \left(X+j\bigl(\theta+\tfrac12\log U\bigr),
                 Y+j\phi\right)_{0\le j<r}\pmod1 ,
\]
where \(X,Y\) are independent Haar variables and \(U\) is independent uniform on \((0,1)\). Every pair of phases occurs. For \(r=1\) the prime mean and the square root of the same prime sum are jointly equidistributed. For \(r\ge2\) ordinary initial-segment block laws have multiple distinct limits.

Under the logarithmic weights \((1/n)/\sum_{m\le N}1/m\), the fixed block has the single limiting law
\[
              (X+jD,Y+jE)_{0\le j<r}\pmod1 ,
\]
where \(X,Y,D,E\) are independent Haar variables. In particular the four consecutive coordinates \(A_n,B_n,A_{n+1},B_{n+1}\) are logarithmically equidistributed on \(\mathbb T^4\). Longer blocks consist of two independent arithmetic progressions on the circle.

### Proof

The prime number theorem with the standard two-term expansions gives, on writing \(T_n=\log n+\log\log n\),
\[
 p_{n+1}=n(T_n-1+o(1)),\qquad S_n=\tfrac12 n^2(T_n-3/2+o(1)).
\]
The usual expansion for \(p_n\) remains valid at \(n+1\) in this form. These expansions also follow by summation from the expansion for the \(n\)-th prime. [Axler, *On the sum of the first n prime numbers*](https://www.numdam.org/articles/10.5802/jtnb.1081/).

The exact differences are
\[
 \Delta A_n=\frac{p_{n+1}-A_n}{n+1},\qquad
 \Delta B_n=\frac{p_{n+1}}{B_{n+1}+B_n}.
\]
Consequently \(\Delta A_n=g(n)+o(1)\), and \(\Delta B_n=b(n)+O(\log\log n/\sqrt{\log n})=b(n)+o(1)\). Both drifts change by \(o(1)\) over any fixed number \(j\) of steps. Telescoping therefore gives \(A_{n+j}=A_n+jg(n)+o(1)\) and \(B_{n+j}=B_n+jb(n)+o(1)\).

For fixed \(0<\delta<1\), uniformly on \(\delta N\le n\le N\),
\[
 g(n)=g(N)+\tfrac12\log(n/N)+o(1),\qquad b(n)=b(N)+o(1).
\]
Thus for fixed integers \(u,v\) and positive \(h\) the \(h\)-shift correlation of \(z_n=e(uA_n+vB_n)\), averaged up to \(N\), equals
\[
 \frac {e(h(ug(N)+vb(N)))}{1+\pi i h u}+o(1).
\]
Indeed on the truncated range one obtains the Riemann integral of \(t^{\pi i h u}\); the omitted fraction has mass at most \(\delta\), and \(\int_0^1t^{\pi i h u}\,dt=1/(1+\pi i h u)\). When \(u\ne0\), the finite van der Corput inequality bounds \(\limsup_N|N^{-1}\sum_{n\le N}z_n|^2\) by a constant times \(H^{-1}(1+\sum_{h\le H}(1+\pi^2h^2u^2)^{-1/2})\); this tends to zero. For \(u=0\) and \(v\ne0\), apply Cilleruelo and Luca's Theorem 4. The Weyl criterion now gives joint equidistribution of \((A_n,B_n)\).

For any nontrivial base frequency \((u,v)\), the vanishing averages also give \(N^{-1}\sum_{n\le N}z_n F(n/N)\to0\) for every fixed continuous \(F\) on \([\delta,1]\), with the sum restricted to that interval. First check step functions by subtracting two initial-segment sums, then approximate \(F\) uniformly. Apply this to a block character with integer coefficients \(k_j,l_j\). Write \(u=\sum k_j,\ v=\sum l_j,\ d=\sum jk_j,\ f=\sum jl_j\). The telescoping formulas give the character \(e(uA_n+vB_n+dg(n)+fb(n))+o(1)\). If \((u,v)\ne(0,0)\), its average tends to zero by the weighted statement. Otherwise the ordinary average is
\[
                 \frac{e(dg(N)+fb(N))}{1+\pi i d}+o(1).
\]
These are exactly the claimed limiting Fourier coefficients. Taking the character \(e(A_{n+1}-A_n)\) gives a nonvanishing coefficient with rotating argument. The square-root difference has rotating argument and asymptotic modulus one.

A character with nontrivial base frequency has logarithmic average zero by partial summation from its vanishing ordinary average. For the other characters put \(t=\log n\). Replacing \(\sum e(dg(n)+fb(n))/n\) by its integral costs \(O_{d,f}(1)\) away from the finite initial range: the derivative with respect to \(x\) of \(e(dg(x)+fb(x))/x\) is \(O_{d,f}(x^{-2})\) for \(x\ge3\). In the \(t\)-variable the phase becomes
\[
        \psi(t)=d\bigl((t+\log t)/2-1/4\bigr)+f\sqrt{t/2}.
\]
If \(d\ne0\), then \(\psi'(t)\to d/2\) and \(\psi''\) is absolutely integrable on \([1,\infty)\), so integration by parts gives a bounded oscillatory integral. If \(d=0,\ f\ne0\), substituting \(s=\sqrt{t/2}\) gives an integral of \(4s e(fs)\), of size \(O_f(\sqrt{\log N})\). After division by \(\log N\) both tend to zero. The surviving characters have \(u=v=d=f=0\), exactly the logarithmic Haar-progression model. This also proves logarithmic equidistribution of \((g(n),b(n))\), hence every phase pair is attained as a subsequential limit.

## Simultaneous near-integer runs

Let \(I,J\) be arcs of lengths \(0<L,M<1/2\), and \(r\ge2\). The logarithmic density of integers \(n\) such that \(A_{n+j}\bmod1\in I\) and \(B_{n+j}\bmod1\in J\) for every \(0\le j<r\) equals
\[
                         \frac{L^2M^2}{(r-1)^2}.
\]
The single-sequence density for an arc of length \(L\) is \(L^2/(r-1)\) for either statistic. Arc endpoints have zero mass under all one-coordinate marginals.

To compute the probability, translate one arc to \([0,L]\). All consecutive differences between representatives in this interval lie in \([-L,L]\). Because \(2L<1\), representatives of one circular displacement in this interval coincide. The lifted points therefore form an ordinary progression with signed step \(y\). Its allowable starting locations have length \(L-(r-1)|y|\) when \((r-1)|y|\le L\), and zero otherwise. Integrating gives \(L^2/(r-1)\). The two progressions are independent under the logarithmic law. Thus arbitrarily long runs enter any prescribed open rectangle in \(\mathbb T^2\), including rectangles around the origin. Every nontrivial arc has upper Banach frequency one and lower Banach frequency zero under either statistic. The ordinary equidistribution used above concerns initial-segment averages.

## Polynomial length inside a prescribed arc

Fix \(0<\alpha<19/40\). For all sufficiently large \(X\) and any fixed nonempty open arc \(I\), some consecutive run of at least \(c_I X^\alpha\) indices in \([X,10X]\) has all \(A_n\bmod1\in I\). In the same range, for any target \(y\in\mathbb T\), there is an \(n\) with \(\|A_n-y\|\le 2X^{-\alpha}\) (with an immaterial \(1+o(1)\) allowance for integer rounding, or constant 3). The corresponding two assertions hold for \(B_n\) in \([X,X\exp(4\sqrt{\log X})]\). Each assertion in this paragraph treats one statistic at a time. For example, the remainder of \(S_n\) from a multiple of \(n\), allowing either sign, is \(O(X^{1-\alpha})\) at some \(X\le n\le10X\).

Here is the quantitative ingredient. For each fixed \(\theta>21/40\), the short-interval prime lower bound supplies \(\gg x^\theta/\log x\) primes in \([x,x+2x^\theta]\) at every sufficiently large \(x\). It is enough to take \(\theta\) arbitrarily close to \(21/40\). This is the lower-count estimate at the end of the proof in Baker, Harman and Pintz. A positive fixed constant instead of 2 in the width would give the same exponents. [Baker, Harman and Pintz, *The difference between consecutive primes, II*, last page](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/BakerHarmanPintz.pdf).

Choose \(\theta>21/40\) with \(\alpha+\theta<1\), and \(H=\lfloor X^\alpha\rfloor\). For \(n\) in either claimed range, \(n=X^{1+o(1)}\). At \(x=p_{n+1}=n^{1+o(1)}\) the lower count dominates \(4H\) since \(\theta>\alpha\). Thus \(p_{n+1+j}-p_{n+1}\ll n^{\theta+o(1)}\) uniformly for \(j\le4H\). Also
\[
 |A_{n+j}-A_n|\ll j\log n,\qquad |B_{n+j}-B_n|\ll j\sqrt{\log n}
\]
by the exact difference formulas. In the first-difference formulas for \(A,B\), subtract their values at \(n\) and \(n+j\). A change in the prime numerator contributes \(O(n^{\theta-1+o(1)})\). For \(A\), the numerator change from \(A_n\), and the change of \(1/(n+1)\), each cost \(O(j\log n/n)\). For \(B\), both root sums in the denominator are comparable to \(n\sqrt{\log n}\); changing them contributes \(O(j\sqrt{\log n}/n)\). Hence, for \(C=A\) and for \(C=B\),
\[
 \max_{0\le j\le4H}|\Delta C_{n+j}-\Delta C_n|
       \ll n^{\theta-1+o(1)} + Hn^{-1+o(1)}
       =o(1/H).
\]

In the mean case compare \(\Delta A_n\) at the integer endpoints of \([X,9X]\). The difference tends to \((\log 9)/2>1\). Choose a level \(m+1/H\), \(m\in\mathbb Z\), between the two actual endpoint values, and use the first upward crossing. Its overshoot is \(o(1/H)\) by the one-step variation bound. For the square-root statistic use the interval \([X,X\exp((7/2)\sqrt{\log X})]\). The endpoint drift increase tends to \(7/(4\sqrt2)>1\), giving the same crossing. The unused right margin in each claimed interval exceeds \(4H\) for large \(X\).

After subtracting \(m\) per step from a real lift of \(C\), the next \(3H\) increments are positive and equal to \((1+o(1))/H\), uniformly. In its first \(2H\) steps this path traverses more than a full turn. It crosses a prescribed target with overshoot at most \(2/H\) for large \(X\). Starting at the left endpoint of an interior subarc of \(I\) and continuing for a sufficiently small fixed multiple of \(H\) yields all the required consecutive values. This argument also applies with arcs that shrink with \(X\) as long as their length times \(H\) tends to infinity, giving a run of order \(|I|H\).

The same proof with any uniform short-interval lower count valid at exponents \(\theta>\theta_0\ge1/2\) gives \(\alpha<1-\theta_0\). Runbo Li's Theorem 2 at \(\theta_0=0.520\), applied with a positive epsilon in its interval exponent, gives \(\alpha<12/25\). The \(19/40\) statements above use the published Baker–Harman–Pintz bound. [Li, *The number of primes in short intervals and numerical calculations for Harman's sieve*, v8](https://arxiv.org/abs/2308.04458v8).

## Verification

The full analytic proofs are written above. The companion Lean 4.33.1 source checks both exact prime-statistic increments, the general fixed-offset affine approximation, its finite-character consequence, the no-wrap assertion, the real triangular integral, and the finite slow-sweep argument. Each declaration's axiom audit is provided in `axioms.txt`. Fourier convergence, the cited prime estimates and their application to these statistics are given in the written argument. Run the file in the pinned project's Mathlib environment with `lake env lean -DautoImplicit=false PrimeAverageBlocks.lean`.

The Python cross-check compares 570 exact finite cyclic-group counts to the short-arc count and prints initial-segment difference-character averages through the first million indices. The limiting absolute Fourier coefficients are \(1/\sqrt{1+\pi^2}\) for the mean difference and 1 for the square-root difference; the finite values illustrate the convergence rate.
