# Simultaneously prime digit power sums of primes

For the base-\(b\) digits \(d_j(n)\), set \(S_k(n)=\sum_j d_j(n)^k\). Let \(N_{b,r}(X)\) count the primes \(p\le X\) for which every \(S_1(p),\ldots,S_r(p)\) is prime.

**Theorem.** For fixed \(b\ge2,\ 1\le r\le b-1\), let
\[
 K_{b,r}=\frac{b-1}{\varphi(b-1)}
 \prod_{\ell\le r,\ \ell\ {\rm prime}}
       \left(\frac{\ell}{\ell-1}\right)^{r-\ell+1}.
\]
The following assertions hold unconditionally.

1. For all sufficiently large \(X\), \(N_{b,r}(X)\ll_{b,r}\pi(X)/(\log\log X)^r\).
2. On a set of \(X\) of logarithmic density one,
\[
  N_{b,r}(X)\sim K_{b,r}\,\frac{\pi(X)}{(\log\log X)^r}.
\]
More precisely, if \(Y=\log_b X\), then for every fixed \(\varepsilon,A>0\), the measure of \(Y\in[H,2H]\) for which the normalized ratio differs from \(K_{b,r}\) by more than \(\varepsilon\) is \(O_{b,r,\varepsilon,A}(H/(\log H)^A)\).
3. For each fixed \(A>0\), uniformly for sufficiently large \(X\),
\[
 N_{b,r}(X)\ge X\exp\!\left(-O_{A,b,r}\!\left(\frac{\log X}{(\log\log X)^A}\right)\right).
\]
In particular infinitely many decimal primes have **all nine** of their first nine digital power sums prime. In that case \(K_{10,9}=260465625/8192\).
4. The logarithmic mean of \(N_{b,r}(X)(\log\log X)^r/\pi(X)\) tends to \(K_{b,r}\).

For the Greathouse cubic/ordinary pair, denote the count of both prime values by \(J\) and of prime cubic values alone by \(D\). The same transfer gives, on a set of logarithmic density one,
\[
 D(X)\sim\frac32\frac{\pi(X)}{\log\log X},\qquad
 J(X)\sim\frac92\frac{\pi(X)}{(\log\log X)^2},\qquad
 \frac{J(X)}{D(X)}\sim\frac3{\log\log X}.
\]
In particular the conditional upper bound of the first manuscript has the correct order. The original unconditional limit \(J/D\to0\) holds along all \(X\). These sharper equivalent formulas are proved here on the stated density-one set. [Original conjecture](https://oeis.org/A091366/internal), [first manuscript](https://github.com/vick33/open-math-agents/blob/4fd832b30c4a59e85d260bc3815aedd3ddb09359/handoffs/greathouse-digit-sums/README.md).

## From digit counts at primes to a Gaussian on an integer lattice

Put \(m=b-1,\ B=b-1,\ Y=\log_b X\). Write \(c=(c_1,\ldots,c_m)\) for the nonzero digit counts. Then \(S_i=\sum_{d=1}^m d^i c_d\). For all nonnegative integer vectors \(c\), Theorem 2.3 of Martin–Mauduit–Rivat with all \(m\) digit counts prescribed gives
\[
 \#\{p\le X:c(p)=c\}
 = B\,\pi(X;S_1(c),B)\, Y^{-m/2}
 f_b\left((c-\mathbf1 Y/b)/\sqrt Y\right)
 +O_\eta\left(\pi(X)Y^{-(m+1)/2+\eta}\right)
\]
for each \(0<\eta<1/2\). Here \(f_b\) is the centered, normalized Gaussian density with covariance matrix \(\Sigma=b^{-1}I-b^{-2}\mathbf1\mathbf1^\top\). This is positive definite also for \(m=b-1\), since the counts of digit 0 are omitted. The paper's characteristic modulus is \(B\) for this selection. [Martin, Mauduit and Rivat, Nombres premiers avec contraintes digitales multiples, Theorem 2.3 and footnote 3](https://www.numdam.org/item/10.24033/bsmf.2781.pdf).

The total effect of replacing prime digit counts by this lattice Gaussian is \(o(\pi(X)/(\log Y)^R)\) for any fixed \(R\), uniformly over all selections of count vectors. Here are the details. In the box \(\|c-\mathbf1Y/b\|_\infty\le C\sqrt{Y\log Y}\), the sum of the displayed error is \(O(\pi(X)Y^{-1/2+\eta}(\log Y)^{m/2})\). Take \(\eta=1/4\). The Gaussian tail outside the box has arbitrarily large polynomial decay in \(Y\) upon increasing \(C\). For the prime tail dominate by *all* integers up to the next power of \(b\). Pad to \(\lfloor Y\rfloor+1\) places and choose digits independently uniformly. Each nonzero digit count is binomial with expectation \(Y/b+O(1)\). A union bound and Hoeffding's inequality give \(O(XY^{-c_bC^2})\), sufficient after dividing by \(\pi(X)\). Extending the resulting Gaussian to \(\mathbb Z^m\) adds an exponentially small contribution from negative coordinates. For reduced classes of fixed \(B\) replace \(\pi(X;v,B)\) by \(\pi(X)/\varphi(B)\) by the PNT in progressions with its classical \(O_{A,B}(X/(\log X)^A)\) error. For other classes only primes dividing \(B\) contribute to that progression count, giving a bounded total after summing the Gaussian. Thus one may sum the normalized Gaussian over
\[
 c\in\mathbb Z^m,\quad (S_1(c),B)=1
\]
with prefactor \(B/\varphi(B)\).

For the first \(r\) powers change integer coordinates to \(z=A c=(S_1,\ldots,S_r,c_{r+1},\ldots,c_m)\). Its nonzero determinant has absolute value \(\Delta=\prod_{j=1}^r j!\): the first \(r\) columns and rows give the positive-power Vandermonde minor with values \(1,\ldots,r\). Set \(\Lambda=A\mathbb Z^m\) and choose \(Q\) divisible by \(B\Delta\), for example \(Q=B\Delta\). The adjugate identity shows that \(Q\mathbb Z^m\subset\Lambda\). Hence membership of \(z\) in \(\Lambda\) is determined by its residue class modulo \(Q\). The extended Gaussian density in \(z\)-coordinates is
\[
  Y^{-m/2} f_b\big(A^{-1}(z-Y\mu)/\sqrt Y\big),
  \qquad \mu=A\mathbf 1/b .
\]
It integrates to \(\Delta\), since it presently carries the *old* lattice normalization. Every \(\mu_i>0\). For central vectors with \(z_1,\ldots,z_r\) prime, these primes exceed \(Q\); since \(z_1=S_1\) the restriction \((S_1,B)=1\) is automatic.

## Testing the Gaussian on prime coordinates

Fix \(Y\in[H,2H]\). Rescale \(z=Y\mu+\sqrt H\,u\). In \(u\)-coordinates write the rescaled Gaussian
\[
 W_Y(u)=(H/Y)^{m/2}f_b\big(\sqrt{H/Y}\,A^{-1}u\big).
\]
These functions integrate to \(\Delta\) and, uniformly in \(Y/H\in[1,2]\), are bounded by \(C\exp(-c\|u\|^2)\); they have uniformly bounded derivatives on compact sets. A unit cube in \(u\)-coordinates corresponds to a product of intervals of length \(\sqrt H\) in \(z\)-coordinates. Brun–Titchmarsh for modulus one bounds the number of primes in any such interval by \(O(\sqrt H/\log H)\), uniformly in its start. Intervals crossing zero are handled by the same upper bound for initial segments, and intervals below zero contain no positive primes. Each free coordinate contributes \(O(\sqrt H)\). Thus after multiplying by \((\log H)^r\), the total contribution of cubes outside \([-R,R]^m\) is \(O(\sum_{\|j\|_\infty\ge R-1}e^{-c'\|j\|^2})\), uniformly for all \(Y\). The same argument without the truncation proves the upper bound in assertion 1.

On the fixed compact box, tile by cubes of a fixed small side \(\delta>0\) (take \(2R/\delta\) integral). Let \(a\in(\mathbb Z/Q)^m\) represent a lattice class for which each of the first \(r\) coordinates is a unit. In a coordinate interval of this cube, a free coordinate in its class has count \(\delta\sqrt H/Q+O(1)\). For coordinate \(i\le r\) we require a prime in the indicated reduced progression, over
\[
 (\mu_iY+u_i\sqrt H,\ \mu_i Y+(u_i+\delta)\sqrt H].
\]
For each fixed tolerance \(\epsilon'>0\), each of the finitely many offsets and each reduced class, its prime count differs from \(\delta\sqrt H/(\varphi(Q)\log H)\) by at most \(\epsilon'\) times this value outside a subset of \([H,2H]\) of measure \(O_{A,\epsilon',\delta,R}(H/(\log H)^A)\). Indeed, Koukoulopoulos' Theorem 1.1 at fixed \(Q\), with his unconditional \(c=12/5+\epsilon\), bounds the integral of the maximum error in the \(\log p\)-weighted count by \(O(hH/(\log H)^A)\) for \(h=\delta\sqrt H\). The starts above are an affine change of variables of derivative \(\mu_i>0\) and lie in a bounded union of dyadic intervals comparable to \(H\). Markov's inequality and \(\log p=\log H+O(1)\) give the assertion. This argument allows the starts of the prime windows to move together and never assumes independence between their errors. [Koukoulopoulos, Primes in short arithmetic progressions, Theorem 1.1, equations (1.2)–(1.3)](https://dms.umontreal.ca/~koukoulo/documents/publications/shortaps.pdf).

Within a cube the prime and free counts multiply exactly, since a fixed lattice class modulo \(Q\) imposes an independent residue condition on each coordinate of \(z\). Upper and lower Riemann sums for \(W_Y\) therefore show that the Gaussian prime-lattice sum, multiplied by \((\log H)^r\), approaches
\[
   \frac{\Delta}{Q^m}\left(\frac Q{\varphi(Q)}\right)^r
   \#\{a\in\Lambda/Q\mathbb Z^m:(a_i,Q)=1\ (1\le i\le r)\}.
\]
For precision, at any fixed final tolerance first choose \(R\) to suppress the Gaussian tail, then \(\delta\) to control the uniformly continuous weights, then the tolerance \(\epsilon'\) for the finitely many short intervals. The exceptional set has the asserted logarithmic saving for *every* fixed power \(A\). Since \(\log\log X=\log H+O_b(1)\) on these dyadic blocks, either logarithm gives the same limit. The \(\Delta\) in front cancels the lattice index: the last display equals
\[
 \left(Q/\varphi(Q)\right)^r
 \Pr_{c\bmod Q}\big(\text{each of the first }r\text{ coordinates of }A c
                 \text{ is a unit mod }Q\big)
\]
because a homomorphism sends the uniform distribution to the uniform distribution on its image and \(\#(\Lambda/Q\mathbb Z^m)=Q^m/\Delta\).

## The local constants

By the Chinese remainder theorem the probability factors prime by prime, and the unit condition sees only reduction mod \(\ell\). For a prime \(\ell\mid Q\) the \(r\) output linear forms over \(\mathbf F_\ell\) are the rows
\((1^i,2^i,\ldots,m^i)\), \(1\le i\le r\). Fermat's theorem shows that rows with exponents equal mod \(\ell-1\) agree (also at zero since every exponent is positive). The first \(s=\min(r,\ell-1)\) rows are independent: restrict to columns \(1,\ldots,s\), multiply the ordinary Vandermonde columns by the nonzero column indices, and obtain a nonsingular minor. Their output is uniform on \(\mathbf F_\ell^s\). All \(r\) outputs are nonzero with probability \((1-1/\ell)^s\). Restoring the prime coordinate densities and the prime-input factor \(B/\varphi(B)\) proves exactly \(K_{b,r}\), including \(b=2,r=1\) with \(\varphi(1)=1\).

For decimal powers \(1,3\) the first two columns are \((1,1),(2,8)\), so \(\Delta=6\). The rows coincide mod 2 and mod 3 and are independent at every larger prime. The factor is \((9/\varphi(9))\cdot2\cdot(3/2)=9/2\). For the cubic observable alone use \(z=(S_3,c_2,\ldots,c_9)\), which has determinant 1. A prime \(S_3>3\) forces \((S_1,9)=1\) because \(S_3\equiv S_1\bmod3\). The row has a unit coefficient 1 at every prime, so its outputs are uniformly distributed locally; the sole factor is \(9/\varphi(9)=3/2\).

The estimates also apply simultaneously throughout the digit lengths whose integer indices form a set of natural density one. Indeed, moving the integer part of \(Y\) to any point of its unit interval shifts each of the finitely many prime-window endpoints by \(O_{b,r}(1)\) with the mesh \(\delta\sqrt H\) fixed. This changes every short-interval count by \(O_{b,r}(1)\), negligible compared with its \(\sqrt H/\log H\) main term. Thus a unit interval containing any good point for the mesh tests consists entirely of points passing the same tests at twice the tolerance. The number of remaining integer intervals is bounded by the exceptional measure, with two boundary intervals allowed.

The dyadic exceptional-measure estimate implies a single set of logarithmic density one on which the asymptotic holds. For example apply the estimate at successive tolerances \(1/j\), take a diagonal choice of sufficiently large dyadic cutoffs, and sum the dyadic exceptional measures. Boundedness from assertion 1 also implies the asserted logarithmic mean, since \(dX/X=(\log b)\,dY\). For any fixed \(A>0\), each sufficiently large \(Y\) has a point \(Y'\) with \(Y-O_A(Y/(\log Y)^A)\le Y'\le Y\) at which the normalized count is at least \(K_{b,r}/2\). Apply the exceptional-measure estimate on \([Y/2,Y]\) with an interval ending at \(Y\) longer than the entire exceptional measure. Monotonicity at \(b^{Y'}\) and the PNT give assertion 3.

## Verification and related work

The accompanying Lean 4.33.1 source proves the positive-power minor formula, its invertibility on distinct nonzero coordinates, the finite-field minor on \(1,\ldots,s<p\), Fermat periodicity including zero, and the exact number \((p-1)^s\) of successful free assignments on adding an arbitrary fixed tail vector. The signed manuscript supplies the analytic Gaussian and average prime-interval transfer. A Python check independently obtains the local factors by inclusion–exclusion over exact finite-field ranks and compares them with direct enumeration for small bases. It covers 455 parameter triples, including the first nine powers in decimal.

The original A091366 statement correction is due to @minimumnz. Harman treated prime values of the ordinary digit sum. The two results of Martin–Mauduit–Rivat and the short arithmetic progression estimate of Koukoulopoulos are published analytic inputs. The lattice projection, explicit product of local factors, simultaneous-prime statement and the Greathouse typical rate are the deductions supplied here. [Harman, Counting primes whose sum of digits is prime](https://cs.uwaterloo.ca/journals/JIS/VOL15/Harman/harman2.pdf), [OEIS correction](https://github.com/lefttosolve2/open-math-agents/pull/151995).
