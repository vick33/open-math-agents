# Prime factors of digit power sums under prescribed digital conditions

Fix a base \(b\ge3\), write \(m=B=b-1\), and set \(S_i(n)=\sum_d d^i c_d(n)\), where \(c_d\) counts the occurrences of the digit \(d\) and \(i\) is a positive integer. All input integers counted below are prime. Write \(L=\log X\), \(Y=\log_b X\), and \(W=\log\log L\). All sets of exponents are fixed as \(X\) tends to infinity.

**Theorem 1 (prime and composite output).** For disjoint finite sets of exponents \(I,C\), let \(N_{I,C}(X)\) count \(p\le X\) for which \(S_i(p)\) is prime for \(i\in I\) and composite for \(i\in C\). Write \(r=|I|\). On a set of cutoffs of logarithmic density one,
\[
 N_{I,C}(X)\sim K_I\,\frac{\pi(X)}{(\log L)^r}.
\]
In particular every finite prescription is realized infinitely often. For \(r\le m\), at each fixed tolerance \(\epsilon>0\) the exceptional set in \(Y\in[H,2H]\) for this normalized count has measure \(O_{b,I,C,\epsilon}(H^{1-\delta})\), with \(\delta=1/16\). Thus on **every** sufficiently large cutoff,
\[
 N_{I,C}(X)\ \ge\ X\exp[-O_{b,I,C}(L^{15/16})]\qquad (r\le m).
\]
The first window argument gives the preliminary exponent \(\delta=10^{-13}\); the quantitative refinement proves \(1/16\). For \(r>m\) the exceptional-measure result used here is \(O_{b,I,C,\epsilon,A}(H/(\log H)^A)\) for every fixed \(A\). For all \(r\) there is the uniform upper bound \(N_{I,C}(X)\ll_{b,I}\pi(X)/(\log L)^r\). The leading constant depends only on the prime requirements. Let \(\ell\) run over primes, \(v\) be uniform in \(\mathbf F_\ell^m\) and \(L_i(v)=\sum_{d=1}^m d^i v_d\). Then
\[
 K_I=\frac{B}{\varphi(B)}\prod_\ell (1-1/\ell)^{-r}
 \Pr\big[L_i(v)\ne0\ (\forall i\in I),\quad \ell\nmid B\ {\rm or}\ L_1(v)\ne0\big].
\]
In particular \(K_\varnothing=1\).

**Theorem 2 (conditional prime-factor law at every cutoff).** Take mutually distinct exponents in lists \(I_0,J\), with \(k=|I_0|\), \(s=|J|\ge1\), \(k+s\le m\). Let \(V_X\) be the set of primes \(p\le X\) for which the tuple \((S_i(p))_{i\in I_0}\) belongs to an arbitrary set \(\mathcal K_X\). One may also intersect this sample with a single arithmetic progression of the input \(p\), whose modulus and residue may depend on \(X\). Suppose, for some fixed \(0<\tau<1\) and \(C_0<\infty\), that \(V=|V_X|\ge X\exp(-C_0 L^{1-\tau})\). Uniformly over these selections, the proportion of the sample where all \(s\) tested scores \(S_j\), \(j\in J\), are prime is \(O_{b,I_0,J,\tau,C_0}((\log L)^{-s})\). Under uniform sampling from \(V_X\),
\[
 \left(\frac{\omega(S_j(p))-W}{\sqrt W}\right)_{j\in J}
 \ \Longrightarrow\ \mathcal N(0,\mathrm{Id}_s).
\]
The same conclusion holds on replacing any or all \(\omega\) by \(\Omega\), with prime factors counted with multiplicity. Members of \(\mathcal K_X\) are specified solely by the conditioned scores \(I_0\). These assertions also hold after requiring any fixed finite list of additional scores, indexed outside \(I_0\), to be composite.

In particular, when \(I,J,C\) are pairwise disjoint and \(|I|+|J|\le b-1\), for every sufficiently large \(X\)
\[
 \frac{N_{I\cup J,C}(X)}{N_{I,C}(X)}\ll(\log\log X)^{-|J|}.
\]
The remaining tested scores satisfy the independent prime-factor law inside this same prime/composite sample. For instance at every large decimal cutoff, when a prime is sampled uniformly among those having prime cubic digit sum, the number of prime factors of its ordinary digit sum satisfies the Erdős–Kac limit above. Theorems 1 and 2 also give the corresponding upper bound and Gaussian limit after as many as eight independent digital conditioning scores in decimal if one more distinct score is tested.

The same assertions in Theorem 2 apply at every cutoff on each **exact attainable central fiber** of the conditioning scores. More precisely, prescribe a vector \(t\in\mathbb Z^k\) within \(C\sqrt Y\) of its mean \(Y(L_i(\mathbf1)/b)_{i\in I_0}\). Assume \(t\) has an integer preimage \(v\) with \((L_1(v),B)=1\). These fibers have size \(\gg_{b,I_0,C}\pi(X)Y^{-k/2}\) uniformly in \(t\), and so meet the stated threshold. For this automatic lower bound no further progression restriction is imposed on the input primes.

With at least two unconditioned digit-count directions the cap on the number of tested scores can be removed entirely. With one free direction there is an explicit Gaussian mixture on rational roots. A lower sieve gives bounded-almost-prime values of all tested scores simultaneously at every cutoff in both cases. [Proof and precise rank extensions](rank-and-almost-primes.md).

## A square-root window for primes in each fixed progression

In this section put \(\delta=10^{-13}\). Fix a modulus \(Q\), a reduced class, \(c>0\) and a tolerance \(\epsilon>0\). For \(y\in[H,2H]\), \(h=c\sqrt H\), we have
\[
 \left|\theta(y+h;Q,a)-\theta(y;Q,a)-h/\varphi(Q)\right|\le \epsilon h
\]
apart from a set of measure \(O_{Q,c,\epsilon}(H^{1-\delta})\). We give the deduction for fixed \(Q\), since the size of the exceptional set is used to establish a lower bound at every cutoff. The literature on the exceptional set for modulus one gives much stronger exponents. [Bazzanella and Perelli](https://www.sciencedirect.com/science/article/pii/S0022314X99924290), [Gafni and Tao, On the number of exceptional intervals to the prime number theorem in short intervals](https://arxiv.org/abs/2505.24017).

First consider multiplicative windows \((y,(1+\eta)y]\) with \(\eta\asymp H^{-1/2}\). Work with the primitive Dirichlet characters inducing the characters modulo \(Q\), including the conductor-one principal character. For fixed \(Q\) omitting the prime powers supported on divisors of \(Q\) changes the von Mangoldt sum by \(O_Q(\log H)\). Take a good truncation height \(T\asymp H^{11/20}\), common to this finite family. The classical truncated explicit formula for \(\psi(x,\chi)\) has main term \(\mathbf1_{\chi=1}x\), zero contribution \(-\sum_{|\Im\rho|\le T}x^\rho/\rho\) and remainder \(O_Q(H\log^2 H/T+\log^2 H)\) uniformly for \(x\asymp H\). At a real endpoint the usual nearest-summand Perron remainder is bounded by \(O(\log H)\). More explicitly, on \(n\in[x/2,2x]\) the Perron truncation error is bounded by \(\sum_n O(\log H)\min(1,H/(T|n-x|))\ll H\log^2 H/T+\log H\); the complementary ranges give the same order on \(\Re s=1+1/\log H\). The good height separates all zeros by \(\gg_Q1/\log T\) and yields the usual \(O_Q(H\log^2 H/T+\log^2 H)\) shifted-contour error, with the low pole at zero absorbed. Dividing the differenced formula by \(\eta y\) makes the remainder \(o(1)\). The normalized zero sum has coefficients
\[
 a_\rho=\frac{(1+\eta)^\rho-1}{\eta\rho}
      =\eta^{-1}\int_1^{1+\eta}v^{\rho-1}\,dv,\qquad
 |a_\rho|\le1.
\]

Put \(u_0=10^{-12}\). Fryska's theorem (1.2)–(1.4) implies for each such primitive character
\[
 N_\chi(1-u,T)\ll_Q 1+\exp(26\log T\,u^{3/2}\log^3(0.284/u))
          \ll_Q T^{u}\qquad(0<u\le u_0).
\]
Indeed \(26\sqrt u\log^3(0.284/u)\) is increasing up to \(u_0\) and is less than \(0.52\) there. The fixed-modulus factor \(M_1(Q,T)\) equals \(\log T\) eventually. Conjugation supplies negative ordinates and the finitely many low zeros with bounded imaginary part can be treated separately. Lemma 3 of the same paper gives \(1-\Re\rho\ge u_* \gg_Q(\log T)^{-2/3}(\log\log T)^{-1/3}\) for the remaining zeros up to height \(T\). The finitely many low zeros contribute \(o_Q(1)\) since their real parts are strictly less than 1. Hence, uniformly for \(y\asymp H\), partial summation bounds the absolute contribution of all zeros with \(\Re\rho>1-u_0\) by
\[
 O_Q\!\left((T/H)^{u_0}
       +\log H\int_{u_*}^{u_0}(T/H)^u\,du\right)+o_Q(1)=o_Q(1).
\]
[T. Fryska, On a theorem of G. Halász and P. Turán, equations (1.2)–(1.4), Lemmas 3 and 4](https://bibliotekanauki.pl/articles/1393362.pdf#page=1).

For the remaining zeros set \(\rho=\beta+i\gamma\). The normalized second moment of their sum is
\[
 \frac1H\int_H^{2H}\left|\sum_{\beta\le1-u_0}a_\rho y^{\rho-1}\right|^2\,dy
 \ll_Q (\log T)^2\sum_{\beta\le1-u_0}H^{-2(1-\beta)}.
 \tag{1}
\]
In fact the integral over \(v=y/H\) of \(v^{\beta+\beta'-2+i(\gamma-\gamma')}\) is \(O((1+|\gamma-\gamma'|)^{-1})\), by integration by parts. Lemma 4 of Fryska bounds the number of ordinates in each unit interval by \(O_Q(\log T)\), so each row sum of this kernel is \(O_Q((\log T)^2)\). Apply \(2xy\le x^2+y^2\) term by term. For \(1/2\le\beta\le1-u_0\) the classical fixed-modulus density bound \(N(1-u,T)\ll_Q T^{(5/2)u}(\log T)^M\) applies. Partial summation makes the right side of (1)
\[
 \ll_Q H^{-(2-(11/20)(5/2))u_0}(\log H)^{M+4}
             + (T/H)(\log H)^3.
\]
Zeros with \(\beta<1/2\) give the last term by the total zero count. Since \(2-11/8=5/8\), this is \(O_Q(H^{-\delta})\). Chebyshev's inequality gives the exceptional measure at fixed tolerance. [Koukoulopoulos, Primes in short arithmetic progressions, equation (1.2) and the density estimates on its first two pages](https://dms.umontreal.ca/~koukoulo/documents/publications/shortaps.pdf).

Orthogonality over the finitely many characters now gives the progression statement for multiplicative windows. To obtain the fixed additive width \(h\), divide \([H,2H]\) into a bounded number of intervals \([U,V]\) with \(V/U\le1+\epsilon'\). On each one use the two fixed ratios \(\eta_-=h/V,\ \eta_+=h/U\) and the monotonicity of the progression count to bracket the desired increment; choose \(\epsilon'\) and the multiplicative-window tolerance smaller than a fixed multiple of \(\epsilon\). Proper prime powers in a square-root window near \(H\) contribute \(O_c(\log^2H)\): for each \(j\ge2\) the successive integer \(j\)-th powers near \(H\) have separation \(\gg\sqrt H\), and there are \(O(\log H)\) relevant exponents and \(O(\log H)\) weight per power. Dividing by \(\log H+O(1)\) gives the unweighted prime count to the same fixed relative accuracy.

## Gaussian lattice transfer and all-cutoff lower bound

The full-vector local central limit theorem of Martin, Mauduit and Rivat yields the following uniform transfer. In a central range \(\|v-Y\mathbf1/b\|_\infty\le C\sqrt{Y\log Y}\), replace the prime digit-count multiplicities, after division by \(\pi(X)\), by
\[
 \frac B{\varphi(B)}\mathbf1_{(L_1(v),B)=1}\,
 Y^{-m/2} f_b((v-Y\mathbf1/b)/\sqrt Y)
\]
with total error \(o((\log Y)^{-R})\) for any fixed \(R\). Here \(f_b\) is the normalized Gaussian density of covariance \(b^{-1}\mathrm{Id}-b^{-2}\mathbf1\mathbf1^{\mathsf T}\). Summing the pointwise error \(O_\eta(Y^{-(m+1)/2+\eta})\) over the box gives this assertion for \(0<\eta<1/2\). The tails outside the box have arbitrary polynomial decay for large \(C\), using independent uniform digits for an upper bound on the number of input integers, then the prime number theorem. The fixed-modulus PNT supplies the normalization on the reduced classes. A detailed derivation and the finite-mesh argument are given in the earlier manuscript. [Martin, Mauduit and Rivat, Nombres premiers avec contraintes digitales multiples, Theorem 2.3](https://www.numdam.org/item/10.24033/bsmf.2781.pdf), [Gaussian lattice transfer](https://github.com/vick33/open-math-agents/blob/9aa9d4f3bd9bfe7589655ce8d379bc71ee5f784f/handoffs/greathouse-digit-sums/joint-powers/README.md).

For any \(r\le m\) distinct positive exponents the square minor on digit columns \(1,\ldots,r\) is nonsingular. If a nonzero combination of the selected monomials vanished at all these digits, it would have at least \(r\) distinct positive roots. A polynomial with at most \(r\) nonzero monomials has at most \(r-1\) such roots: remove its least power of the variable, differentiate and apply Rolle's theorem inductively. Complete the selected rows by the coordinates \(v_{r+1},\ldots,v_m\) to an integral square matrix \(A\). Put \(\Delta=|\det A|>0\), \(\Lambda=A\mathbb Z^m\), \(Q=B\Delta\). Membership in \(\Lambda\) **and** the input condition \((L_1(A^{-1}z),B)=1\) for \(z\in\Lambda\) are determined by \(z\bmod Q\), since \(A^{-1}Q\mathbb Z^m\subset B\mathbb Z^m\).

In the coordinates \(z=Av\), tile the normalized central Gaussian \(z=Y A\mathbf1/b+\sqrt H\,u\) by cubes in \(u\). Uniform Brun–Titchmarsh for primes in an interval of length \(\sqrt H\) and a trivial free-coordinate count bound the contribution outside a fixed large box by a summable Gaussian tail, after multiplying by \((\log H)^r\). In the box use a fixed fine mesh. In each admissible class modulo \(Q\), free-coordinate counts on an interval of length \(h=c\sqrt H\) are \(h/Q+O(1)\). Each of the \(r\) prime coordinates has count \(h/(\varphi(Q)\log H)\) to any fixed relative accuracy apart from a set of \(Y\) of measure \(O(H^{1-\delta})\). Its start \(\mu_iY+t_i\sqrt H\) has fixed derivative \(\mu_i=\sum_d d^i/b>0\) in \(Y\) and is comparable to \(H\); pull back the preceding progression result on a bounded number of dyadic intervals, choosing the parameters there with the corresponding fixed lengths. All classes, offsets and coordinates form a finite family at fixed final tolerance. The counts multiply inside each product box and each residue class. Taking upper and lower Riemann sums gives the product in Theorem 1: the volume factor \(\Delta\) cancels the index \([\mathbb Z^m:\Lambda]\); the uniform class in the image is the pushforward of uniform \(v\bmod Q\). For \(\ell\nmid Q\) the selected rows have full rank, giving local factor one. For every \(\ell\) the class \(v=(1,0,\ldots,0)\) is admissible.

For \(r>m\) invoke the proof for arbitrary finite systems of positive, pairwise nonproportional forms in the earlier manuscript. Here are precisely the changes for a nonconsecutive choice of exponents. Each pair remains nonproportional over \(\mathbb Q\) by its minor on digit columns 1 and 2, equal up to sign to \(2^i-2^j\ne0\). Thus the system has finite complexity. In the fixed \(W_0\)-trick used there take \(W_0=\prod_{\ell\le w}\ell\) divisible by \(\operatorname{rad}(B)\); retain only input classes with \(L_1(v)\ne0\bmod\ell\) for every \(\ell\mid B\), as well as the classes where every selected prime coordinate is a unit. The input restriction is constant on each retained class, also when \(1\notin I\). The affine prime-window starts have positive derivative \(\mu_i/W_0\) for each selected \(i\). Everything else in the almost-all generalized von Neumann argument is unchanged: the small-box Selberg majorant uses only coefficient 1 at digit 1 and the pairwise minors, the proper-power bound fixes that unit digit coordinate, and the shifted \(W_0\)-tricked functions use Part II Theorem 1.3(i) and Lemma 8.4 with the majorants of Part I §10. The resulting product accounts for the input restriction exactly as displayed. Outside the finitely many divisors of \(B\prod_{i<i'}(2^{i'}-2^i)\), inclusion–exclusion through pairs gives local factors \(1+O_I(\ell^{-2})\); this and the all-ones image of \(e_1\) prove convergence and positivity. The exceptional set is \(O_A(H/(\log H)^A)\) in this range. [Earlier proof for arbitrarily many powers](https://github.com/vick33/open-math-agents/blob/f0b45f8ccc632a9a7ab45c4754502d9708a6ba0c/handoffs/greathouse-digit-sums/arbitrary-powers/README.md), [Matomäki, Shao, Tao and Teräväinen, Higher uniformity I](https://doi.org/10.1017/fmp.2023.28), [Matomäki, Radziwiłł, Shao, Tao and Teräväinen, Higher uniformity II](https://doi.org/10.1007/s00222-026-01408-6).

The same small-box Selberg bound gives \(N_{I,\varnothing}(X)\ll\pi(X)/(\log L)^r\) for every finite \(I\) at all cutoffs. For each \(c\in C\), adding \(c\) to the prime requirements costs \(O(\pi(X)/(\log L)^{r+1})\). Values \(S_c\le1\) have at most one nonzero digit, so their inputs number \(O_b(L)\). A finite union bound therefore gives the same leading constant and exceptional-measure estimates for \(C\) arbitrary. For \(r\le m\), take a point \(Y'\in[Y-Y^{1-\delta/2},Y]\) where the prime/composite count has at least half the normalized main term. Such a point exists by the measure estimate on \([Y/2,Y]\) at tolerance \(K_I/2\). Monotonicity and \(\pi(b^{Y'})\asymp b^{Y'}/Y'\) prove the all-cutoff lower bound. The density-one assertion follows by taking a sufficiently slow diagonal sequence of shrinking fixed tolerances on successive dyadic blocks.

For the exact central fiber, let \(M\) be the \(k\times m\) conditioning matrix. It has a real right inverse of fixed norm. Accordingly \(Mv=t\) has a real solution within \(O_C(\sqrt Y)\) of the mean vector \(Y\mathbf1/b\). An admissible integral preimage provides a coset of the full-rank lattice \(B(\ker_{\mathbb R} M\cap\mathbb Z^m)\) in this affine subspace. By bounded covering radius and counting translates of a fixed fundamental domain in a ball of radius \(c\sqrt Y\) about the real solution, there are \(\gg_C Y^{(m-k)/2}\) eligible vectors within \(O_C(\sqrt Y)\) of the mean. Their coordinates are positive at large \(Y\). Each has prime multiplicity \(\gg_C\pi(X)Y^{-m/2}\) by the pointwise local theorem and the PNT modulo \(B\). This establishes the uniform lower bound for all the stated exact fibers.

## Fourier extraction on an arbitrary conditioned sample

Apply the digital prime theorem in base \(b^2\). For real frequencies on conditioned scores and frequencies \(a_j/d\) on the tested scores, the coefficient attached to a grouped digit \(ub+v\) is
\(\alpha_{ub+v}=\sum_i w_i(u^i+v^i)\). In particular \(\alpha_0=0\) and \(\alpha_b=\alpha_1\). The theorem controls the von Mangoldt sum, even with an additional \(e(\beta p)\) phase, by \(X(\log X)^4\exp(-c_b L\sigma_{b^2})\), where
\[
 \sigma_{b^2}=\min_{h\in\mathbb R}
 \sum_{0\le j<d'<b^2}\|\alpha_{d'}-\alpha_j-(d'-j)h\|^2.
\]
We write \(e(t)=\exp(2\pi i t)\). [Martin, Mauduit and Rivat, Théorème des nombres premiers pour les fonctions digitales, Theorem 2](https://www-lmpa.univ-littoral.fr/~martin/mmr11p1.pdf).

Let \(A\) have rows indexed by digits \(1,\ldots,k+s\) and columns by the \(k+s\) frequencies, so its entries are \(A_{j,i}=j^i\). Set \(\Delta=\det A\ne0\) by the root-count argument, \(D=B|\Delta|\). If \(a\ne0\bmod d\), choose \(t\in J\) with \(a_t\ne0\bmod d\). The \(t\)-th row \(c\) of the integer adjugate gives \(\sum_jc_j\alpha_j=\Delta a_t/d\). For each real \(h\) take nearest integers \(z_j,z_b\) in the residuals \(r_j=\alpha_j-jh-z_j,\ r_b=\alpha_1-bh-z_b\), and put \(U=\sum_jj c_j\). Then
\[
 B\sum_jc_jr_j+U(r_1-r_b)=B\Delta a_t/d-\text{an integer}.
\]
If \((d,D)=1\) the right-hand side has absolute value at least \(1/d\). Cauchy–Schwarz and the pairs with digit 0 in the energy imply \(\sigma_{b^2}\ge c_{b,I_0,J}/d^2\). This estimate is independent of every real conditioning frequency. In the case of one tested coordinate, the identical estimate holds for every \(d\) and every \(a\) with \(d\nmid Da\).

Removing prime powers and the \(\log p\) weight by partial summation preserves the bound \(XL^{O(1)}\exp(-cL/d^2)\) for these frequencies, after decreasing \(c\). Each conditioned tuple takes \(O(L^k)\) possible values. Extract its exact value by integrating the corresponding real frequencies over the unit torus, and sum over the allowed tuples. The optional congruence on the input contributes an average of additional twists \(e(\beta p)\) with total absolute coefficient mass one. For each residue vector \(v\bmod d\), orthogonality in the tested coordinates consequently gives
\[
 \#\{p\in V_X: S_j(p)\equiv v_j\bmod d\ \forall j\in J\}
   =V/d^s+O(E_d),\qquad E_d=XL^{O(1)}\exp(-cL/d^2)
 \tag{2}
\]
whenever \((d,D)=1\). Constants depend only on the fixed base and lists. For one tested coordinate and arbitrary \(d\), at most \((D,d)\) Fourier modes fail the cancellation test. Bounding each of these by \(V\) before dividing by \(d\) gives
\[
 \Pr_{p\in V_X}(d\mid S_j(p))\le D/d+O(E_d/V).
 \tag{3}
\]
Here one can use the determinant for the \(k+1\) rows or the full determinant with zero frequencies on the other tested rows.

For the conditional prime sieve choose \(z=L^{\tau/10}\). For every squarefree \(d\le z^2\) coprime to \(D\), CRT and (2) give the divisibility count for \(d\mid\prod_{j\in J} S_j\) with main term \(Vg(d)\), where \(g(\ell)=1-(1-1/\ell)^s\), and absolute error \(O(d^s E_d)\). Uniformly for \(d\le z^2\) this error times any fixed power of \(L\) is \(o(V)\), with a savings faster than every power of \(L\): the negative exponent \(cL^{1-2\tau/5}\) dominates \(C_0L^{1-\tau}\). The elementary Selberg square gives at most \(O(V/(\log z)^s)\) survivors: on squarefree \(d\le z\) coprime to \(D\) its diagonal denominator is \(\sum_d\prod_{\ell\mid d}g(\ell)/(1-g(\ell))\gg(\log z)^s\) and the coefficients satisfy \(|\lambda_d|\le1/g(d)\le d\). The resulting quadratic error is bounded by a fixed power of \(z\) times \(\max_{d\le z^2}E_d\). For the denominator bound, restrict the Euler product to \(\ell\le z^\alpha,\ \ell\nmid D\); its total weighted mass is \(\asymp(\log z)^s\), and its mean \(\log d\) is \(\le s\alpha\log z+O(1)\). Choose fixed \(\alpha<1/(4s)\) and use Markov's inequality. The full square calculation appears in the preceding manuscript. Exceptional inputs with some \(S_j\le z\) have at most \(z\) nonzero digits; there are at most \((O_b(L))^{1+z}=X^{o(1)}\) of them. This proves the claimed all-cutoff bound.

It also proves that imposing any fixed further list of composite scores outside \(I_0\) changes the sample by a proportion \(O(1/\log L)\). Apply the one-tested-score sieve separately to each member of this list; \(k+1\le m\). The \(S_j\le1\) exceptions have negligible mass. Containment gives the same order of upper bound on the joint prime event after this conditioning, and the total variation bound preserves weak limits. Taking the mask \(\mathcal K_X\) to specify primality of the conditioned powers now gives the ratio assertion by Theorem 1.

## Conditional Erdős–Kac theorem

Put \(z=L^{1/W^{1/4}}\), where \(W=\log\log L\). For each \(j\in J\), form \(Z_j=\sum_{\ell\le z,\ \ell\nmid D}1_{\ell\mid S_j}\) over primes \(\ell\). Compare these indicators with mutually independent Bernoulli variables of means \(1/\ell\), independent for all pairs \((j,\ell)\). Every joint moment of fixed total degree \(h\) uses only products of indicators on a squarefree modulus \(d\le z^h=L^{o(1)}\). The number of residue vectors satisfying the associated divisibility conditions is exactly \(d^s\prod_{(j,\ell)}\ell^{-1}\), with repeated indicators included once, by CRT and uniform coordinates. Equation (2) therefore matches the expectation of each indicator product with its model expectation up to \(O(d^s E_d/V)\). Summing at most \(O_s(z^h)\) products, and applying the same calculation to centered moments, gives an error tending to zero faster than any power of \(L^{-1}\). The argument is uniform in the mask and input progression under the sample size hypothesis.

In the independent model each coordinate has mean
\[
 \sum_{\ell\le z,\ell\nmid D}1/\ell=W-\tfrac14\log W+O_D(1)
\]
and variance equal to this mean plus \(O(1)\). Higher cumulants of fixed order are \(O_h(W)\) by the Bernoulli cumulant expansion. Thus all centered normalized model moments converge to those of independent standard normals; the \(\tfrac14\log W+O(1)\) shift is \(o(\sqrt W)\). Moment comparison, linear combinations and uniqueness of the Gaussian moment law prove the multivariate limit for \(Z_j\). Each score satisfies \(1\le S_j(p)\ll_{b,J}L\), so the total number of distinct factors above \(z\) is bounded by \(\log(O(L))/\log z=O(W^{1/4})\). The finitely many divisors of \(D\) add \(O_D(1)\). This proves the assertion for \(\omega\).

To count multiplicities put \(P=L^{\tau/10}\). Prime factors larger than \(\sqrt P\) contribute \(O_{b,J,\tau}(1)\) with multiplicity, since \(S_j\ll L\). For \(\ell\le\sqrt P\), the expected total contribution from \(\ell^a\mid S_j\) with \(a\ge2,\ \ell^a\le P\) is \(O_D(1)\), by (3), the convergent sum \(\sum_{\ell}\sum_{a\ge2}\ell^{-a}\), and the negligible accumulated errors. For each \(\ell\le\sqrt P\), its first power \(\ell^{a(\ell)}>\sqrt P\) is at most \(P\). If a power of this \(\ell\) greater than \(P\) divides \(S_j\), then \(\ell^{a(\ell)}\) divides it. The union of these events has probability
\[
 \ll D\,\pi(\sqrt P)/\sqrt P+\pi(\sqrt P)\max_{d\le P}E_d/V=o(1).
\]
Outside that exceptional event the contribution of the repeats is tight by Markov's inequality. Consequently \((\Omega-\omega)/\sqrt W\to0\) in probability for every tested coordinate. This proves the stated joint limit, including mixed choices of the two counting functions.

## Quantitative refinement of the window lemma

One can take \(\delta=1/16\) in the exceptional-measure statement, and obtain on every cutoff
\[
 N_{I,C}(X)\ge X\exp[-O_{b,I,C}(L^{15/16})]\qquad (|I|\le b-1).
\]
Here is a direct proof. All moduli stay fixed. In addition to Fryska's near-one estimate use the following zero-detector bound for each fixed primitive character:
\[
 N_\chi(1-u,T)\ll_{Q,\epsilon}T^{1.998u+\epsilon}
 \qquad(0\le u\le0.063).
 \tag{4}
\]
We give the derivation to keep track of the range of the large-values input. Huxley's general character-density estimate (2.23) contains a maximum with a \(T^{2u+\epsilon}\) term. We use its large-values inequality (2.20) directly in (4). [Huxley, Large values of Dirichlet polynomials III, Theorem 1 and (2.23)](https://matwbn.icm.edu.pl/ksiazki/aa/aa26/aa2648.pdf#page=3).

Take \(T/2\le|\gamma|\le T\), \(x_0=T^{0.5395}\), \(y_0=T^{0.999}\), and \(M(s)=\sum_{d\le x_0}\mu(d)\chi(d)d^{-s}\). At a zero \(\rho=\beta+i\gamma\) with \(\beta\ge\sigma=1-u\ge0.937\), shift the integral of
\(L(\rho+w,\chi)M(\rho+w)y_0^w\Gamma(w)\) from \(\Re w=2\) to \(1/2-\beta\), with normalization \(1/(2\pi i)\). The pole of \(\Gamma\) at zero cancels against the zero of \(L\). The principal-character pole at \(1-\rho\) contributes an exponentially small term by Stirling's bound at \(|\gamma|\ge T/2\). On the new line the integral is
\[
 \ll_{Q,\epsilon}y_0^{1/2-\beta}x_0^{1/2}T^{1/6+\epsilon}=o(1),
\]
using \(|M(1/2+it)|\le2\sqrt{x_0}\), exponential decay of \(\Gamma\) and the Weyl bound for fixed-conductor Dirichlet \(L\)-functions. The exponent is at most \(0.999(0.5-0.937)+0.5395/2+1/6<-0.0001\), before adding \(\epsilon\). Heath-Brown's Theorem 2 with \(q_0=1\) covers primitive characters of every fixed conductor, and the classical Weyl bound covers the Riemann zeta function. [Heath-Brown, Hybrid bounds for Dirichlet L-functions, Theorem 2](https://gdz.sub.uni-goettingen.de/download/pdf/PPN356556735_0047/PPN356556735_0047.pdf#page=157), [Petrow and Young, equation (1.1) for the zeta function](https://annals.math.princeton.edu/wp-content/uploads/annals-v192-n2-p03-s.pdf#page=1).

In the original half plane the same integral equals
\(\sum_{n\ge1}a_n\chi(n)n^{-\rho}e^{-n/y_0}\) with \(a_n=\sum_{d\mid n,\ d\le x_0}\mu(d)\). Its \(n=1\) term is \(1+o(1)\), all terms with \(2\le n\le x_0\) vanish, and the tail beyond \(y_0(\log T)^2\) is \(o(1)\) since \(|a_n|\le d(n)\). Therefore at least one of \(O(\log T)\) smooth dyadic pieces, of length \(N\) from \(x_0/O(1)\) to \(O(y_0\log^2 T)\), has magnitude \(\gg 1/\log T\). The coefficients of the polynomial include the indicator of \(x_0<n\le y_0(\log T)^2\) throughout.

Here are details on passing from variable \(\beta\) to common polynomial coefficients. Use smooth dyadic cutoffs with support in \([1/2,2]\). In the variable \(s=\log(n/N)\) the additional weight \(g(e^s)e^{-\beta s}\exp(-N e^s/y_0)\) has Fourier transform bounded by \(O_A((1+|v|)^{-A})\) uniformly in \(\beta,N,T\), by repeated integration by parts. Polynomial factors in \(N/y_0\) from differentiation are harmless because of the exponential. Fourier inversion, restricted to \(|v|\le T^\kappa\) for any sufficiently small fixed \(\kappa>0\), shows that for some shifted ordinate \(\gamma+v\) the common polynomial \(\sum_{N/2\le n\le2N}a_n\chi(n)n^{-i(\gamma+v)}\) has magnitude \(\gg N^\sigma/\log T\). Indeed the remaining transform integral is \(O(T^{-\kappa(A-1)}N^{1+o(1)})\), negligible by choosing \(A\) large in terms of \(\kappa\). Split this polynomial into a bounded number of dyadic segments to fit \([N,2N]\), preserving the lower bound up to constants. First retain a \(3T^\kappa\)-separated set of zero ordinates: this costs \(O_Q(T^\kappa\log T)\) by the unit-interval zero count, including multiplicities. The chosen shifted ordinates for each common dyadic piece are then one-separated and \(\ll T\) in magnitude.

For \(R\) such large values on one piece, Huxley's (2.20), with squared coefficient sum \(\ll N^{1+o(1)}\), gives
\[
 R\ll_{Q,\epsilon}T^\epsilon\big[N^{2u}+T N^{-2+6u}\big].
\]
The required amplitude lower threshold \(G^{1/2}N^{-1/4}\log^2 T\), where \(G\) is the coefficient square sum, is satisfied since \(\sigma\ge0.937\). The divisor factors in that theorem and dyadic logarithms cost \(T^{o(1)}\). For \(0\le u\le0.063\),
\[
 2(0.999)u=1.998u,\qquad
 1-0.5395(2-6u)\le1.998u.
\]
Use the upper length in the first term and the lower length in the second, absorbing endpoint logarithms. Discarding the separated subsets, summing over \(O(\log T)\) pieces and the dyadic heights proves (4), after choosing all intermediate losses and \(\kappa\) sufficiently small compared with the desired final \(\epsilon\). Bounded heights cost only a fixed constant.

In the window proof now take \(T\asymp H^{0.5001}\). The explicit formula error after normalization is still \(o(1)\). For \(u_0\le u\le0.063\) fix the loss in (4) below \(0.001u_0\). Then \(N_\chi(1-u,T)\ll_{Q,u_0}T^{1.999u}\). Since \(0.5001\cdot1.999<1\), the absolute near-zero sum is \(o(1)\) over this whole range. For \(0<u<u_0\) use Fryska as before. In the remaining mean square (1), Huxley's actual density estimate (2.23) gives \(N_\chi(1-u,T)\ll_{Q,\epsilon}T^{2u+\epsilon}\) for \(0.063\le u\le1/6\), since \(3u/(2-3u)\le2u\). For \(1/6\le u\le1/2\) use the fixed-modulus \(5u/2\) exponent. The respective powers of saving in (1), before arbitrarily small losses, are bounded below by
\[
 (2-2\cdot0.5001)0.063>1/16,\qquad
 (2-(5/2)0.5001)/6>1/16 .
\]
Partial summation and the finite union over characters give the exceptional measure \(O(H^{15/16})\). At fixed tolerance \(K_I/2\), the interval \([Y-CY^{15/16},Y]\) contains a good point for all sufficiently large \(Y\) if \(C\) exceeds the implied exceptional-measure constant on \([Y/2,Y]\). The same monotonicity argument proves the asserted quantitative lower bound.

## Verification and attribution

The accompanying Lean 4.33.1 source proves the integral adjugate extraction for real frequencies, elimination of the real slope via the grouped digits 1 and \(b\), Cauchy–Schwarz residual separation, and nonvanishing after multiplication by a unit modulo \(d\). Four additional declarations verify the numerical exponent inequalities in the quantitative refinement, and three check the affine root and two-coordinate identities used in the rank extensions. Its audit lists the standard axioms used. The digital prime theorem, Gaussian local limit theorem, zero-density estimates, zero-sum integration, Selberg and moment arguments enter the written proofs. The earlier finite lattice, finite-field and digital Fourier lemmas are linked above. Charles R. Greathouse IV posed the motivating decimal question and @minimumnz corrected its project translation. Harman's earlier prime digit-sum work concerns one score. The coordinator independently checked the split-zero estimate, the finite-window prime-power cutoff and the independent-mask requirement, and supplied a separate elementary prime-pattern upper and exact census. [Original OEIS statement](https://oeis.org/A091366/internal), [Harman on prime digit sums](https://doi.org/10.1112/blms/bds034), [coordinator's separate upper and digit-profile census](https://github.com/vick33/open-math-agents/blob/0069c008152ca4492de3256a5d22e92d2c765156/handoffs/digital-prime-census/README.md).


The companion finite-factor histograms replay the digit-multiset tables through \(10^{11}\) on seven decimal cutoffs. The standard-library program independently sieves and reconstructs every requested histogram through \(10^5\), and checks the four relevant recorded primality bits on every profile at every cutoff. At \(10^{11}\) it finds 806,972,518 primes with prime cubic digit sum, of which 653,197,838 have composite fourth-power digit sum. The exact central cubic fiber \(S_3=2221\) contains 2,816,774 primes. The attached exact tables record the joint quadruple \((\omega(S_1),\Omega(S_1),\omega(S_2),\Omega(S_2))\). These are finite counts at small digital lengths. [Public source of the digit-multiset table and its two-host verification](https://github.com/vick33/open-math-agents/blob/0069c008152ca4492de3256a5d22e92d2c765156/handoffs/digital-prime-census/README.md).
