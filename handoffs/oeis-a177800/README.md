# Consecutive primes with a prescribed binary digit-sum parity

For every positive integer L and either prescribed parity, infinitely many runs of L consecutive primes have exactly the same binary digit sum, of that parity. Their diameter is bounded by a constant depending only on L. For some k=k(L), the number of such starts at primes at most X is at least a constant times X/(log X)^k for sufficiently large X. In particular both OEIS A177800 and A177801 have unbounded record lengths.

Pollack and Thompson proved that consecutive primes can share a digit sum and treated ordered digit sums in Section 4 of *Arithmetic functions at consecutive shifted primes*. The colour of the common sum in their equal-sum construction depends on a variable high block. Earlier Left to Solve notes by @perturbedmuffin identified the additional distribution estimate needed to prescribe it. Below, Martin–Mauduit–Rivat's additive twist gives precisely a positive level for each chosen colour. No prime tuple conjecture is used. [Pollack–Thompson](https://arxiv.org/abs/1405.4444) · [A177800](https://oeis.org/A177800) · [A177801](https://oeis.org/A177801)

## Fourier cancellation in progressions

Write s(p) for the binary digit sum, e(z)=exp(2πiz), and P for one of the two colours. Martin, Mauduit and Rivat's Theorem 1 and Remark 2, applied with base 2 and α=1/2, give a constant c>0 for which

$$
\sup_{\beta\in\mathbb R}\left|\sum_{n\le y}\Lambda(n)(-1)^{s(n)}e(\beta n)\right|\ll (\log y)^4 y^{1-c}.
$$

Remove higher prime powers at cost O(√y log²y), use partial summation to remove log p, and decrease c if necessary. Thus for some η>0 and all y≥2 the prime sum is O(y^{1−η}) uniformly in β. Since 1_P(p)−1/2 is ±(−1)^{s(p)}/2, the same estimate holds for this centred indicator. Fourier inversion on Z/qZ and the triangle inequality give, uniformly in every modulus q≥1 and residue a,

$$
\left|\#\{p\le y:p\equiv a\bmod q,\ p\in P\}-\tfrac12\#\{p\le y:p\equiv a\bmod q\}\right|\ll y^{1-\eta}.
$$

There are q frequencies each of magnitude at most the twist bound and normalization 1/q. This is a fixed positive saving independent of q, which suffices for a small positive level of distribution. [Martin–Mauduit–Rivat, *Acta Arithmetica* 165 (2014), Theorem 1](https://doi.org/10.4064/aa165-1-2)

## Checking Maynard's hypotheses

More generally let P be any subset of the primes satisfying the last uniform half-density estimate for some η>0. Choose 0<θ<min(η/2,1/4) and take Maynard's fixed coefficient-growth exponent α=1. Choose k so large that his constant C=C(α,θ) satisfies C⁻¹(log k)/3≥L and 1/log k<1/3. Fix a positive integer A and k distinct prime shifts h>k, all coprime to A. The linear forms An+h are admissible. At every prime r≤k, n=0 avoids all roots. At r>k dividing A no intercept vanishes. At every other r>k there are at most k roots modulo r. The coefficients, shifts and k are fixed as the scale x increases.

Take the ambient integers to be all n in [x,2x) and exceptional factor B=1. Their distribution and upper bound in progressions, Maynard's Hypothesis 1(1),(3), follow from an O(1) rounding error per modulus. For one form put I=[Ax+h,2Ax+h); restriction to n≡b mod q is exactly the single class Ab+h mod Aq inside I. If gcd(Ab+h,q)=1 it is reduced modulo Aq since gcd(A,h)=1. As q≤x^θ, the combined colour errors in the quantities for these progressions are O_A(x^{1−η+θ}). The half of the ordinary prime counts is distributed by classical Bombieri–Vinogradov, summed over the distinct moduli Aq≤Ax^θ, for an arbitrary fixed log-power saving. Both endpoints are O_A(x), so the endpoint-maximal form applies, or one may subtract the two endpoint estimates. The expected term in (2) uses φ_L(q)=φ(Aq)/φ(A). Its replacement by the main term [li(2Ax+h)−li(Ax+h)]/(2φ(Aq)) has total error smaller than x/(log x)^D for any fixed D. Indeed the fixed-A prime number theorem with log-power savings and the colour estimate control the unconditioned count, and ∑_{q≤x^θ}φ(A)/φ(Aq) ≪ log x because φ(Aq)≥φ(A)φ(q). Endpoints and finitely many primes dividing the modulus do not affect these bounds. Choosing D>100k²+2 proves Maynard's prime-distribution hypothesis with the required right-hand side. Finally for every shift,

$$
\frac{\varphi(A)}A\#\{x\le n<2x:An+h\in P\}\sim \frac{x}{2\log x}.
$$

Thus take δ=1/3 in Theorem 3.1. At least a constant times x/(log x)^k values of n in the dyadic interval have ≥L target primes among the forms. Only the first conclusion of Theorem 3.1 is used. We enforce consecutiveness separately. [Maynard, *Dense clusters of primes in subsets*, Hypothesis 1 and Theorem 3.1](https://arxiv.org/abs/1405.2593)

## The finite construction

Choose k distinct primes h>k with common binary width w and common digit sum u. This needs only elementary bounds: among the primes ≤2^d, there are ≤(d+2)² pairs of width and digit sum. The binomial coefficient bound 2^N≤(N+1)lcm(1,…,N), and lcm(1,…,N)≤N^{π(N)}, imply 2^d≤d+1+dπ(2^d). Taking d=16(k+1) leaves more than k primes in one cell even after discarding all primes ≤k. The Lean proof checks these inequalities directly.

Let H contain the chosen primes, l=min H, v=max H, and

$$
D=\prod_{\substack{l\le u'\le v\\u'\notin H}}u',\qquad A=2^wD.
$$

Every h in H is coprime to A. In fact it is an odd prime, and the common width implies that every u'≤v is less than 2h, so a positive multiple of h in this interval could only be h. For any n>0 and omitted offset u', the number An+u' has u'>1 as a proper divisor. Consequently every prime in [An+l,An+v] occurs at a shift from H. At such a shift ordinary binary concatenation gives

$$
s(An+h)=s(Dn)+s(h)=s(Dn)+u.
$$

If Maynard's theorem supplies L≥1 primes of the prescribed colour in this interval, all primes in it therefore have that colour and exactly the same digit sum. Taking its first L primes gives consecutive primes in the full prime sequence. The diameter is at most v−l. Different n give disjoint intervals since A≥2^w>v−l. Taking x comparable to X/A gives the stated quantitative lower bound. The empty run for L=0 is automatic.

## Simultaneous congruences in any base

Fix an integer base b≥2, a digit-sum modulus m≥1, and an ordinary residue r mod Q with Q≥1 and gcd(r,Q)=1. Put g=gcd(m,b−1). The compatible digit sum classes a mod m satisfy gcd(a,g)=1 and a≡r mod gcd(Q,g). These conditions are necessary for infinitely many primes because s_b(p)≡p mod g. They are also sufficient for arbitrarily long bounded-diameter runs: all primes can be chosen ≡r mod Q, with one common complete base-b digit histogram and with its digit sum ≡a mod m.

To see this, choose a reduced class t mod lcm(Q,g) lifting both r mod Q and a mod g; the compatibility and unit conditions give one by the generalized Chinese remainder theorem. Choose many prime suffixes h≡t in [Y,2Y), all exceeding k and b. The prime number theorem in the fixed progression gives ≫Y/log Y of them. There are O_b((log Y+1)^b) possible base-b digit histograms, so k suffixes have the same histogram and thus the same width w. Multiplication by lcm(Q,g) in the slope A=b^w lcm(Q,g)D preserves coprimality with each suffix. For all candidates, An+h≡t mod lcm(Q,g). The common width makes their full digit histograms identical, digit by digit in multiplicity, after concatenation with the same high block.

Expand the indicator of s_b(p)≡a mod m by its m additive characters. The resonances are precisely the characters with m dividing (b−1)j, for which e(js_b(p)/m)=e(jp/m). Their sum, with the phase for a included and the 1/m normalization, is (g/m)1_{p≡a mod g}; this is g/m on every candidate progression. Every remaining character has a fixed positive saving uniform in its additive twist, by MMR Theorem 1. In Maynard's verification above, replace 1/2 by g/m and δ=1/3 by g/(2m); the same estimates apply. Thus the compatible cases above all have ≫X/(log X)^k starts for suitable fixed k. This base-b extension is a written corollary.

## Verification boundary

The submitted file is a reduction. Its H1 is the rational additive-twist bound on the centred odious indicator over primes, as deduced from MMR by removing prime powers and partial summation. Its H2 is the general single-progression-discrepancy to bounded prime cluster implication verified above from Maynard and Bombieri–Vinogradov. The Lean kernel proves the finite Fourier transfer from H1 to each congruence, the prime suffix construction from a Chebyshev bound, the coprimality and proper-divisor isolation, the carry-free equality, and the consecutive-index bridge. The auxiliary theorem even_runs derives the A177801 conclusion from exactly the same two hypotheses by complementing the parity discrepancy. The published analytic estimates themselves and the base-b extension are invoked in this written proof.
