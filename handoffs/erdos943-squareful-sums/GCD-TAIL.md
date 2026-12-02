# The limiting gcd has a square-root tail

Choose a positive ordered pair (a,b) of powerful integers uniformly among all a+b≤X. As X tends to infinity its gcd has a limiting law D. For that law, as G tends to infinity,

```
Pr(D>G) ∼ K / √G.
```

The finite-X probability is O(1/√G) uniformly for 1≤G≤X. The explicit product for K truncated at primes up to ten million is 2.26611050. Its omitted Euler factors change it by a multiplicative factor between 0.9999996 and 1.002534. This is a bound for the product truncation. [Euler evaluation and interval checks](gcd-tail-constant.json) · [Earlier local distribution and counting estimates](GCD-DISTRIBUTION.md)

**Exact masses.** Let δ₁=Pr(D=1), and write t=√p. The earlier finite-prime calculation gives local tail probabilities tₚ(k) for the p-adic gcd valuation. Subtract successive tails. At k=1 the difference vanishes. At k≥2 its ratio to the mass at valuation zero equals λₚ p^(−k), where

```
λₚ = t(t+1)/(t²−t+2) = 1+2(t−1)/(t²−t+2).
```

Thus for powerful g the exact mass is δ₁ a(g)/g, with a(g)=∏_{p|g} λₚ. Put a(g)=0 otherwise. One has 1≤λₚ≤2 and λₚ−1≤2/√p.

**Partial sums.** Its Dirichlet series factors as ζ(2s)H(s), where

```
H(s)=∏ₚ [1+(λₚ−1)p^(−2s)+λₚ p^(−3s)].
```

This follows by multiplying each local series by 1−p^(−2s). The remaining coefficients h(d) are nonnegative and H(1/2) is absolutely convergent. Hence Σ_{g≤Y}a(g)=Σ_d h(d)⌊√(Y/d)⌋∼H(1/2)√Y by dominated convergence. Partial summation over g>G gives K=δ₁H(1/2). The bound on omitted H-factors follows from log(1+u)≤u and Σ_{n>P}4n^(−3/2)≤8/√P. The previous gcd calculation bounds the omitted δ₁ factors below by 1−4/P.

**Finite-X bound.** The count of positive powerful integers at most X divisible by a specified powerful g is at most a constant times √(X/g) times ∏_{p|g}(1+p^(−1/2)). For each p^e exactly dividing g, remove p^e from the integer unless its exponent is e+1, in which case remove p^(e+1). The remainder is powerful and the bound follows from Q(y)≪√y. Squaring the bound and summing over powerful g≥G dominates the number of ordered pairs with gcd≥G.

Put W(m)=∏_{p|m}(1+p^(−1/2))². Its divisor expansion has nonnegative squarefree coefficients with local weight 2/√p+1/p, so Σ_{m≤u}W(m)≪u by the convergent product ∏(1+2p^(−3/2)+p^(−2)). Write each powerful g uniquely as a²b³ with squarefree b. Since W(g)≤W(a)W(b) and Σ_b W(b)b^(−3/2)<∞, Σ_{g≤Y powerful}W(g)≪√Y. Dyadic summation gives Σ_{g≥G powerful} W(g)/g≪1/√G. The total pair count is asymptotic to a positive constant times X. This proves the claimed finite-X probability.

**Moments.** For real s<1/2 the finite-X expectations of gcd^s converge to E[D^s]. The uniform tail gives uniform integrability for 0<s<1/2, and nonpositive powers are bounded. For s≥1/2 the expectations diverge by fixed truncation. For the limiting law the truncated critical moment E[√D; D≤G] is asymptotic to (K/2)log G. For s>1/2, E[D^s; D≤G]∼K G^(s−1/2)/(2s−1). Both follow by partial summation from the asymptotic for Σ a(g).

**How many representations share the same sum and gcd?** Write L=log X, α=1−2^(−1/3), κ=2^(2/3)−1. For fixed 0≤β<α, the probability that a random positive ordered powerful pair has at most L^β representations with its own sum and gcd is

```
O( L^(−(α−β)/2) (log L)^(κ/2) ).
```

Blomer–Granville bound the number V(X) of representable sums by O(X L^(−α)(log L)^κ). If the gcd is ≤G, there are O(√G) possible powerful gcds. For each of these and each possible sum, the exceptional pairs contribute at most L^β. The contribution with gcd>G is O(X/√G) by the uniform estimate above. Taking G=L^(α−β)/(log L)^κ balances the terms. The estimate uses the original sum a+b. [Blomer and Granville, Corollary 2](https://dms.umontreal.ca/~andrew/PDF/quadraticforms.pdf) · [Blomer's logarithmic exponent](https://doi.org/10.1112/S0024610704006040)

The unbounded-limit assertions on this page are conventional proofs. [Primitive moment lower bounds](PRIMITIVE-MOMENTS.md) · [Finite enumeration and Lean witnesses](LARGE-WITNESSES.md)

The finite-X moment at s=1/2 is of order log X. At s>1/2 it is of order X^(s−1/2), with constants depending on s. The uniform tail gives both upper bounds by integration up to X. For the critical lower bound take every g=k²≤X/X₀. Scaling positive coprime square pairs by g gives at least cX/g pairs of gcd exactly g once X/g≥X₀, by the primitive quarter-disk count. The mean of the square root of the gcd therefore dominates a fixed multiple of the harmonic sum over k≤√(X/X₀). Above criticality the diagonal pairs a=b=k² alone give the claimed power. The finite counting step for comparing sum-and-gcd classes has a separate Lean certificate. [Finite fiber lemma](Erdos943FiniteFibres.lean) · [Axiom receipt](Erdos943FiniteFibres.log)
