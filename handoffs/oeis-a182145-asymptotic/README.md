# Fixed XOR values of consecutive prime gaps

Let \(p_n\) be the \(n\)-th prime and \(g_n=p_{n+1}-p_n\). For a nonnegative integer \(v\), put
\[
 N_v(X)=\#\{n:X\le p_n<2X,\ g_n\mathbin{\mathrm{XOR}}g_{n+1}=v\}.
\]
OEIS A182145 records that 30 led the frequencies below 60 at the cutoff \(1\le n<2,126,795,281\). The project statement asks for that specific finite comparison. At that cutoff the earlier independent segmented sieve by @i-kacba found 132,683,757 occurrences of 30 and 103,371,958 of 2, the runner-up. The new results here concern longer ranges. [OEIS A182145](https://oeis.org/A182145) · [Project statement and earlier computation](https://lefttosolve.com/p/oeis-a182145).

**Unconditional bound.** Uniformly for \(0\le V\le\log X\),
\[
 \#\{X\le p_n<2X:|g_n-g_{n+1}|\le V\}
     \ll \frac {X\sqrt{V+1}}{(\log X)^{3/2}} .
\]
In particular every fixed XOR value has relative density zero among the primes. More generally the proportion with XOR at most \(V=o(\log X)\) tends to zero, since the absolute difference of two nonnegative integers never exceeds their XOR.

**Conditional asymptotic.** Assume the quantitative uniform prime-tuples conjecture specified below. For every fixed even \(v\ge0\),
\[
 N_v(X)\sim K\eta_v\,\frac X{(\log X)^2},\qquad
 K=\prod_{p>2}\Bigl(1+\frac1{(p-1)^3}\Bigr).
\]
Here and below Euler products indexed by \(p\) run over primes. For \(v>0\), take a uniformly random binary word \(a\) modulo a power of 2 greater than \(v\), and set \(c=(a\mathbin{\mathrm{XOR}}v)-a\). Then
\[
 \eta_v=\mathbb E_a\prod_{\substack{p>2\\p\mid c}}
       \left(1-\frac1{p^2-3p+3}\right).
\]
For \(v=0\) the same product uses every odd prime. Every fixed odd \(v\) has zero occurrences for \(X>2\).

The maximizers of the leading constant among fixed positive even values are exactly the powers of two. Each has \(\eta_{2^j}=1\) for \(j\ge1\); \(\eta_0<1\). In particular
\[
          \eta_{30}=\frac{1096801}{1286376}=0.852628625\ldots.
\]
Thus under the stated conjecture, each of 2, 4, 8, 16 and 32 eventually outcounts 30. The same asymptotic and ranking hold in initial segments with prime values up to \(X\), by summing dyadic intervals. Equivalently they hold in initial segments of prime indices by the prime number theorem. The leading term ties the five powers below 60.

## Finite local calculation

Fix even \(v\). Once the low bits of the first even gap \(a\) are specified, the second gap is \(a+c\) with a fixed even \(c=v-2(a\mathbin{\mathrm{AND}}v)\). For positive \(v\), \(c\ne0\) since XOR with \(v\) changes at least one bit. Prescribing even parity leaves the distribution of \(c\) unchanged because the lowest bit of \(v\) is zero.

For distinct integer offsets \(\mathcal H\) define \(\nu_p(\mathcal H)\) to be the number of their residues mod \(p\), and put
\[
 \mathfrak S(\mathcal H)=\prod_p\frac{1-\nu_p(\mathcal H)/p}{(1-1/p)^{|\mathcal H|}}.
\]
Consider the three endpoints \(0,a,2a+c\). At \(p=2\) the factor is 4. At any odd \(p\), averaging over \(a\bmod p\) is equivalent to counting pairs \(x,y=x+a\) for which \(x,y,2y-x+c\) are all nonzero. There are \((p-1)^2\) initially available pairs \((x,y)\). The last constraint removes \(p-1\) pairs when \(p\mid c\) and \(p-2\) otherwise. After normalization the generic local factor is \(p(p^2-3p+3)/(p-1)^3=1+1/(p-1)^3\). A prime dividing \(c\) multiplies that factor by \((p-1)(p-2)/(p^2-3p+3)\). Additional independently averaged offsets \(z_1,\ldots,z_r\bmod p\) each introduce a factor \(1-1/p\) in the survival probability, canceled by normalization. This also applies at 2. Hence the local product on a fixed even dyadic class is exactly \(4K\) times the product of the displayed penalties for \(c\).

If \(v=2^j\), flipping its one bit gives \(c=\pm 2^j\) for every \(a\). If positive even \(v\) has at least two set bits, the class \(a=0\) modulo the dyadic period gives \(c=v\), which has an odd prime divisor. Its positive-density contribution is strictly less than 1 and every other contribution is at most 1. This proves the classification of the weights independently of any hypothesis on primes. The product for \(c=0\) converges to a positive number strictly less than one.

## Effective arithmetic average

We give details of passing from finite local counts to an average of singular series. Fix \(r\ge0\), \(k=3+r\), and distinct integer entries of
\[
             \mathcal H=(0,a,2a+c,z_1,\ldots,z_r).
\]
Average \(a,z_1,\ldots,z_r\) in a bounded dilate of scale \(G\) in dimension \(m=r+1\), optionally imposing one fixed dyadic progression on \(a\). The regions needed here are boxes and the ordered or unordered interior regions \(0<z_i<2a+c\), with \(a\) restricted to an interval; all have boundedly many flat faces. For \(a\) even and fixed even \(c\) with \(|c|=O(G)\), the sum of \(\mathfrak S\) is its lattice volume times the product of averaged local factors, with error \(O_{r,\epsilon,q}(G^{m-1+\epsilon})\). Lattice volume means Euclidean volume divided by the fixed progression modulus \(q\). If \(c\) varies with \(G\), the same error is uniform for \(|c|\le C G\) at fixed \(C,r,q\), and the main factor uses that value of \(c\).

Here is a proof. Handle \(p\le 2k\) and the progression modulus first by a bounded modulus. For the other primes divide each local factor by \((1-k/p)/(1-1/p)^k=1+O_k(p^{-2})\), whose product converges to a positive constant. The remaining factor is \(1+w_p\), where \(0\le w_p=(k-\nu_p)/(p-k)\ll_k1/p\), vanishing unless \(p\) divides a pairwise difference. Expand their product as a sum of \(w_d=\prod_{p\mid d}w_p\) over squarefree \(d\) coprime to the fixed modulus. For a tuple of distinct integer shifts the product \(\Delta\) of its pairwise differences is nonzero and \(O_{k,C}(G^{k(k-1)/2})\). Since \(w_d\le C_k^{\omega(d)}/d\) and \(w_d=0\) unless \(d\mid\Delta\), the contribution from \(d>G\) at this tuple is \(O_{k,\epsilon}(G^{-1+\epsilon})\) by the elementary divisor bound \(\sum_{d\mid |\Delta|}\mu^2(d) C_k^{\omega(d)}\ll_{k,\epsilon}|\Delta|^\epsilon\), with the exponent rescaled.

For \(d\le G\), the support mod a prime \(p\mid d\) lies on the union of at most \(\binom{k}{2}\) proper affine hyperplanes. Each difference includes a coefficient 1 or 2 in a free variable; for the primes under consideration it is invertible. Therefore at most \(C_k^{\omega(d)}d^{m-1}\) residue vectors mod \(d\) contribute. Counting each lattice class in the polytope has error \(O_{k,q}((G/d)^{m-1}+1)\): only the fundamental cubes meeting a boundary face can contribute an error. For \(m=1\) this gives \(O(1)\). After the weight bound, the total error at this \(d\) is \(O_{k,q}(G^{m-1}(C'_k)^{\omega(d)}/d)\); summing gives \(O_{k,q,\epsilon}(G^{m-1+\epsilon})\). Removing actual coincident shifts, which occupy \(O(G^{m-1})\) lattice points, costs at most this much in the truncated expansion since \(\sum_{d\le G}C_k^{\omega(d)}/d\ll_{k,\epsilon}G^\epsilon\). Finally the average of \(w_d\) is \(O_k((C'_k)^{\omega(d)}/d^2)\); restoring \(d>G\) in the main term costs \(O(G^{m-1+\epsilon})\). The Chinese remainder theorem now separates the complete local averages calculated above.

This adapts the method of averaging singular series in the prime-tuple problem to the constrained third endpoint; the local answer need not equal 1 on this family. [Gallagher-type averages and previous results, Kuperberg](https://arxiv.org/abs/2210.09775).

## Actual primes, unconditionally

Put \(L=\log X\). The upper-bound sieve for distinct prime triples of shifts of size \(O(L^2)\) gives \(\ll \mathfrak S(\mathcal H)X/L^3\); an inadmissible tuple has no realizations here for large \(X\). This uniform version is an immediate instance of the Selberg prime-tuple bound. [Lichtman and Teräväinen, Lemma 2.3](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/C19085D31D180641DCE8C6208B5061DA/S2050509422000548a.pdf/on_the_hardylittlewoodchowla_conjecture_on_average.pdf).

For \(|g_{n+1}-g_n|\le V\) with \(a=g_n\le Y\), sum that bound over even \(c\) with \(|c|\le V\) and \(0<a\le Y,\ a+c>0\). The effective average with \(r=0,q=2\) is \(O(Y)\) uniformly for \(|c|\le Y\), since the local product is at most \(4K\). Thus the number is \(O((V+1)XY/L^3)\). All first gaps larger than \(Y\) have starting primes mutually separated by at least \(Y\), hence contribute \(O(X/Y+1)\). Choose \(Y=\max(V,L^{3/2}/\sqrt{V+1})\), which has the same order as the second quantity for \(0\le V\le L\). This gives the claimed upper bound.

## Consecutiveness under the quantitative prime-tuples conjecture

The analytic input is the following uniform strengthening of Hardy–Littlewood. For each fixed \(k\) and \(A>0\), uniformly for distinct nonnegative shifts \(\mathcal H\) of size \(k\) and diameter at most \((\log X)^4\) that contain 0, the number of \(x\in[X,2X)\) with every \(x+h,\ h\in\mathcal H\), prime is
\[
              \mathfrak S(\mathcal H)\int_X^{2X}\frac{dt}{(\log t)^k}
                               +O_{k,A}(X/(\log X)^A).
\]
This is conjectural. Using the separate logarithms \(\log(t+h)\) in the singular integral makes a smaller error than the one displayed. We use only fixed orders, although arbitrarily large fixed orders occur in one Bonferroni limit. No separate hypothesis about very large consecutive gaps is required.

First restrict to \(0<a\le TL\), with \(T>0\) fixed. For each admissible pair \(a,b=a\mathbin{\mathrm{XOR}}v>0\), impose primality on the three endpoints and exclude every additional prime at shifts \(0<z<a+b,\ z\ne a\). Apply alternating Bonferroni bounds to this latter condition. In the term counting \(r\) unordered interior primes, sum the tuple conjecture and apply the effective arithmetic average with \(m=r+1\). The interior volume is \((2a+c)^r/r!\) and omitting collisions or the individual point \(z=a\) changes only the lower-order error. Asymptotically \(L\) may replace \(\log t\) here for fixed \(T,r\). The dyadic classes of even \(a\) supply density \(1/2\) and average local product \(4K\eta_v\). Consequently the normalized \(r\)-th term after division by \(X/L^2\) tends to
\[
                  2K\eta_v\int_0^T (2u)^r/r!\,du .
\]
The alternating exponential series converges uniformly on \([0,T]\). Sending the two Bonferroni truncation orders to infinity proves the restricted limit \(K\eta_v(1-e^{-2T})\).

For completeness, we control the discarded tail on this smaller-than-prime-density scale. Take dyadic \(G<a\le2G\) with \(TL\le G\le L^3\), and \(Y=\lfloor G/2\rfloor\). For each prime triple count the additional primes \(Z\) at shifts \(1,\ldots,Y\). These offsets avoid the endpoints for large \(X\), since \(v\) is fixed. A consecutive triple has \(Z=0\). Write \(\mu=Y/L\). On endpoint triples, \(1_{Z=0}\le (Z-\mu)^4/\mu^4\).

For \(0\le r\le4\), the falling factorial \((Z)_r\) counts ordered distinct interior offsets. The arithmetic-average estimate on the box \((G,2G]\times[1,Y]^r\), summed over the dyadic classes of \(a\), gives
\[
 \sum_{\mathrm{endpoint\ triples}} (Z)_r
   = 2K\eta_v GY^r\int_X^{2X}\frac{dt}{(\log t)^{3+r}}
      +O_{v,r,\epsilon}\!\left(\frac{XG^{r+\epsilon}}{L^{3+r}}\right)
      +O_{v,r,A}(X G^{r+1}/L^A).
\]
The expression includes only the original integer endpoints, with their multiplicity in \(a\). An \(O(1)\) boundary change to \(G\) or \(Y\) costs at most the stated error. Uniformity of the conjecture covers all boxes, since all shifts are \(O(L^3)\). Choose \(A\) large enough for these fixed orders.

Expanding \((Z-\mu)^4\) in falling factorials gives coefficients \(O(1+\mu^{4-r})\) at order \(r\). In the combined main terms the four moments are exactly those of a Poisson variable of mean \(\lambda_t=Y/\log t\), at each integration point. Its fourth moment about \(\mu\), divided by \(\mu^4\), is \(O(\mu^{-2}+L^{-4})\): use \(\mathbb E[(Z-\lambda_t)^4]=\lambda_t+3\lambda_t^2\), \(|\lambda_t-\mu|=O(\mu/L)\), and \((u+w)^4\le8(u^4+w^4)\). The effective arithmetic error after dividing by \(\mu^4\) contributes \(O_{v,\epsilon}((XG/L^3)G^{-1+\epsilon})\). With \(A\) sufficiently large the remaining errors contribute \(o(X/L^2)\) after summing all boxes. Consequently the tail in units \(X/L^2\) is bounded by
\[
 \sum_{\substack{G\ {\rm dyadic}\\ TL\le G\le L^3}}
    O_v\left(\frac L G+\frac{G}{L^5}+\frac{G^\epsilon}L\right)+o(1)
                  =O_v(1/T)+o(1)
\]
for fixed \(0<\epsilon<1/3\). The boxes may start at \(G=TL\) and double from there. Gaps \(a>L^3\) contribute \(O(X/L^3+1)\) by separation alone. Letting \(T\to\infty\) proves the full asymptotic.

## Verification

The Lean file checks the all-odd-prime endpoint count in \(\mathbb Z/p\mathbb Z\), the binary shift, the power-of-two maximizing property, the strict inequality for every positive nonpower, and the exact rational value at 30. Its seven audited declarations use only standard Lean axioms. The Python program independently enumerates the local finite-field count at ten primes and computes the exact rational weights for every even \(2\le v<60\). The analytic averages, sieve argument and conditional asymptotic are written in this document. The finite 2012-cutoff computation was previously performed and recorded on the project desk.
