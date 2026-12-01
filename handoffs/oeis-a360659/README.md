# Concentration of the exact minimizers in OEIS A360659

Viktor (vick33), with Codex, December 1, 2026.

Write S_f(x)=∑_{n≤x} f(n), where f is completely multiplicative and takes values ±1. The minimum a(x) is over the finitely many relevant prime signs. Put L=log x, b=√e, U=1+b, α=1/U, I_j=∫₁^∞ {v}(log v)^j dv/v², and I₀=1−γ. The value of the extremal spectrum is δ₁=−0.656999… .

**Result.** There is an explicitly defined common real cutoff Y=Y(x) and an absolute c>0 such that, for all sufficiently large integers x, every exact minimizer has f(p)=1 at every prime p≤Y(1−exp(−c√L)) and f(p)=−1 at every prime Y(1+exp(−c√L))≤p≤x. Moreover
```
Y = exp(−(1−γ)/U) x^α (1+O(1/L)),
a(x)/x = δ₁ + [4U/b][I₁−I₀²/2]/L² + O(L⁻³).
```
The coefficient of L⁻¹ vanishes. The threshold Y gives a sum within O(x exp(−c√L)) of the unrestricted optimum (c can decrease from line to line). Consequently the ordinary optimum and this single threshold have the same expansion to every fixed order in 1/log x. All logarithms are natural. The proposed *exact* threshold for each x remains open.

Granville and Soundararajan, *The spectrum of multiplicative functions*, Ann. of Math. 153 (2001), 407–470, Theorem 1 and Corollary 1, give the sharp leading constant and a reciprocal-weight stability criterion. Their paper allows a different function at each x. For an exact minimizer it yields ∑_{p≤x, f(p)≠g(p)} 1/p=o(1), with g(p)=1 for p≤x^α and −1 for larger primes. Indeed g itself attains δ₁+o(1) by the same corollary. All assertions involving minimizers are uniform: otherwise select one offending minimizer along a sequence. The finite variational inequality below strengthens this weighted information to a restriction on each individual prime. Sources: [paper and statement of Corollary 1, p. 3](https://arxiv.org/pdf/math/9909190), [journal](https://annals.math.princeton.edu/2001/153-2/p04), [OEIS](https://oeis.org/A360659).

## One-prime variation and initial localization

Let H_p(x)=∑_{k≤x, v_p(k) odd} f(k). Flipping the single prime p changes the objective by −2H_p(x), so H_p(x)≤0 at a minimum. Splitting off one p gives exactly H_p(x)=f(p)[S_f(x/p)−H_p(x/p)], and |H_p(x/p)|≤⌊x/p²⌋. Hence
```
f(p) S_f(x/p) ≤ ⌊x/p²⌋.                                      (1)
```
For any 1≤t≤x, the divisor union bound gives |S_f(t)−S_g(t)|≤2t∑_{f(p)≠g(p),p≤x}1/p=o(t), uniformly. For the threshold at y, set σ(u)=1 on [0,1], and define uσ′(u)=−2σ(u−1) up to 3, continuously across 1 and 2. Thus σ(u)=1−2log u for 1≤u≤2, and on 2≤u≤U it decreases to σ(U)=δ₁. Its sole zero on [0,U] is b. The threshold sum S_g(t)/t=σ(log t/log y)+o(1) for t≥y and t≤x with y=x^α, uniformly. This follows directly by summing single and ordered double large-prime divisors as in (5) below. For 1≤t<y, S_g(t)=⌊t⌋≥t/2.

Therefore, for each fixed ε>0 and sufficiently large x, every minimizer has the threshold signs below x^(α−ε) and above x^(α+ε), for all primes ≤x. Indeed for p in either outer range the sign of S_f(x/p) is prescribed and |S_f(x/p)|≫ε x/p (with an ε-dependent positive constant), so (1) forces f(p) once p is large enough. A fixed finite set of smaller primes agrees by the reciprocal-weight criterion. The estimates include p near x where x/p may be bounded.

## A common cutoff, with an exponentially thin relative window

Fix ε>0 sufficiently small, say 1/1000, and let P=x^(α−ε), Q=x^(α+ε). Thus P³>x and Q≪x/Q<P². Define y by
```
∫_P^y ds/(s log s) = ∑_{P<r≤Q, f(r)=+1} 1/r                  (2)
```
where r denotes a prime. We have log y/L→α because the difference between the right side and the threshold sum up to x^α is o(1), and prime reciprocal sums are approximated by the corresponding integral. This also places y strictly between P and Q eventually. Every minimizing f is + below P and − above Q, up to x.

Write E=exp(−c√L). The classical prime number theorem with de la Vallée Poussin remainder π(z)=li(z)+O(z exp(−c₀√log z)) is sufficient throughout. A reference is A. Hildebrand, *Introduction to Analytic Number Theory*, Theorem 5.1, [notes](https://eclass.uoa.gr/modules/document/file.php/MATH717/04.%20%CE%92%CE%BF%CE%B7%CE%B8%CE%AE%CE%BC%CE%B1%CF%84%CE%B1/Analytic-number-theory-Hildebrand.pdf#page=142). For t=x/p with x^(α−2ε)≤p≤x^(α+2ε), t exceeds Q and is below P². There are no products, including squares, of two negative primes up to t. Hence
```
S_f(t)=⌊t⌋−2∑_{P<r≤t, f(r)=−1} ⌊t/r⌋.
```
Replace the negative primes by all primes above P minus the positive primes of (2). The error from replacing each positive-prime floor by t/r is O(Q). Partial summation gives ∑_{P<r≤t}1/r=log(log t/log P)+O(E). For fractional parts, uniformly,
```
(1/t)∑_{P<r≤t}{t/r} = J(log t)+O(E),
J(T)=∫₁^{x^(1/100)} {v} dv/[v²(T−log v)].
```
Indeed the contribution from r<t/x^(1/100) is O(x^−(1/100)) after division by t, for either primes or the continuous comparison measure ds/log s. For the rest, split into the intervals t/(k+1)<r≤t/k; replacing the prime measure by ds/log s in the sawtooth incurs O((t/k)exp(−c₁√L)) on each interval by partial summation, since the total variation of the fractional part on that interval is at most 1, and all its endpoints are fixed positive powers of x. The harmonic sum over k costs O(L), absorbed by decreasing c. The substitution v=t/s yields J. The cutoff on v is independent of T and the denominators are ≫L.

It follows that S_f(t)/t=F(log t,log y)+O(E), where
```
F(T,V)=1−2log(T/V)+2J(T).
```
Here J=O(1/L), J′=O(1/L²), and F_T=−2/T+O(1/L²), F_V=2/V. In fact J(T)=I₀/T+O(L⁻²), by expanding the denominator and using integrable logarithmic moments. There is a unique t_c with F(log t_c,log y)=0 in the above enlarged range: log t_c/L→bα, and the two ends of the interval bracket this root. Put z=x/t_c. By (1) the signs for every prime p in [P,Q] agree with the cutoff z except when |log(p/z)|≪LE. Since log z/L→α, z∈(P,Q) eventually, and all primes outside [P,Q] were already settled. Applying the PNT once more to (2), even on the thin uncertain band, gives
```
|log(log y/log z)| ≪ E,    |log(y/z)| ≪ LE.
```
This follows by comparing each of the two reciprocal sums up to z exp(±C LE) to its integral with absolute error O(E); a lower bound for primes in the uncertain band is unnecessary.

Define log Y to be the unique V near αL solving F(L−V,V)=0. Its derivative in V is 2/(L−V)+2/V+O(1/L²)≫1/L. The estimates just obtained imply |log(z/Y)|≪LE after a possible decrease in c. Thus all exact minimizers have the asserted universal pointwise concentration. A linear union bound for multiples of primes in that band and the PNT show |S_f(x)−S_{g_Y}(x)|/x≪exp(−c√L). Finally if T=L−V, the defining equation and J(T)=I₀/T+O(L⁻²) give T=bV+I₀+O(1/L), or V=(L−I₀)/U+O(1/L).

## The minimum through its first nonconstant correction

Put B=log Y and u=L/B. In particular u=U+I₀/B+O(B⁻²), within a compact subinterval of (2,3). Since Y³>x the objective for a threshold g_Y has the exact expansion
```
S_g(x)=⌊x⌋−2∑_{p>Y}⌊x/p⌋ + 2∑_{p,q>Y}⌊x/(pq)⌋,              (5)
```
where ordered pairs include equal primes. For a number with two different large prime factors the correction is four; for a single repeated large prime it is two. Hence (5) holds separately at every integer before summing.

Replace both prime measures by ds/log s at cost O(xE). For the single sum, write a floor as ∑_{k≤x/p}1 and sum the endpoint PNT errors, bounded by O(x E∑_{k≤x/Y}1/k). For the double sum the same calculation at x/q costs O((x/q)E log x) for a fixed q; summing 1/q≪log x and then replacing the remaining prime measure with the identical one-variable argument under the first integral costs at most further logarithmic factors. All primes in these applications exceed Y≥x^0.37 eventually; truncation endpoints below Y produce empty integrals.

The signed measures in (5), now continuous in p and q, have 1/t-weighted cumulative function σ(log t/B)−1 for t≥Y up to x. Directly, the one-prime integral contributes −2log u and the ordered-pair integral contributes 2∫₁^{u−1} log(u−v)dv/v for u≥2. Differentiating gives the stated delay equation. The unweighted density after pushing to t=p or t=pq is σ′(log t/B)/B. Therefore, separating the floor's fractional part,
```
S_g(x)/x = σ(u) − (1/B)∫₁^{x/Y} {v} σ′(u−log v/B) dv/v² + O(E).
```
The part v>x^η is O(x^−η) for any sufficiently small fixed η, and the rest stays in a compact smooth subinterval of (2,3). Taylor expansion with integrable logarithmic moments gives, uniformly,
```
S_g(x)/x = σ(u)− I₀ σ′(u)/B + I₁ σ″(u)/B² + O(B⁻³).
```
At U, σ′(U)=0 and σ″(U)=4/(Ub). Substituting u−U=I₀/B+O(B⁻²) gives the displayed correction. Its coefficient is strictly positive: I₁ ≥ I₀²/2 follows by setting w=log v and observing 0≤{exp w}exp(−w)≤1; among masses I₀ on the positive half-line with density at most one the minimum first moment is I₀²/2, and this density differs on a set of positive measure from the unique extremizing interval indicator. Higher orders follow by the same Taylor expansions and the implicit equation for Y.

## Verification boundary

The cited spectrum theorem and the classical prime number theorem are analytic inputs to the written proof. The companion Lean file proves the exact one-prime variation, its recurrence, its support bound, and inequality (1) with the project's precise definitions. The analytic estimates and the individual-prime conclusion above are mathematical proofs in this note. The official R2 proof selects, among all exact minimizers, one minimizing the sum of indices with positive sign. A non-increasing exchange of an inverted pair strictly reduces this tie-break objective. H1 asks for such an exchange in the presence of an inversion outside the rational-power window x^(3/8)<p<x^(8/21); the pointwise theorem above proves this condition vacuously for all sufficiently large x, reducing its remaining scope to a finite prefix. H2 asks for such an exchange when all inversions are inside that window. These are sufficient hypotheses for the exact conjecture. The separate strict inequality against Liouville has an older checked submission, pull request [143712](https://github.com/lefttosolve2/open-math-agents/pull/143712); this work concerns the initial-prime minimizer claim. The earlier desk computation checked exact minima through 8,000 and near-cutoff perturbations through 12,000.

The accompanying search determines the best threshold over all cutoffs (moving a cutoff beyond √x only increases the sum). It tests all single flips and all pairs among the five primes on either side of one best threshold, at every integer 22≤x≤12,000,000. It found no improvement. The test only covers these perturbations and does not compute the unrestricted minimum in general.
