# Primitive representations in Erdős problem 943

Write r(n) for the number of ordered pairs of nonnegative powerful integers with sum n. Zero satisfies the catalogue predicate. Write C(g,m) for the number of **positive**, coprime ordered pairs u+v=m such that every prime occurring to exponent one in u or v divides g.

## Exact decomposition

For n>0,
```
r(n) = 2 [n powerful] + Σ C(g,n/g),   g | n and g powerful.
```
If a+b=n with a,b positive powerful, their gcd g is powerful since the minimum of two positive prime exponents of size at least two is at least two. Set u=a/g, v=b/g. At primes outside g the exponents in these coordinates are unchanged. Conversely, if g is powerful and the prime-exponent condition holds, gu and gv are powerful. Since u and v are coprime, their lifts have gcd exactly g and the divisor fibers are disjoint. The first term counts the two zero endpoints. For arbitrary g>0, the map (u,v) ↦ (g²u,g²v) is injective into representations at g²m, so C(g,m) ≤ r(g²m). Both statements are checked by Lean. [Exact count and embedding](PowerfulPrimitiveSum.lean) · [Prime normalization](PowerfulNormalization.lean)

It follows that the pointwise conjecture is equivalent to C(g,m) ≪ε (gm)^ε, uniformly over positive g,m and for every ε>0. For the forward implication apply the conjecture with exponent ε/2 at g²m ≤ (gm)². For the converse use the decomposition with ε/2 and τ(n) ≪ε n^(ε/2). The official reduction allows endpoints in the primitive pairs and groups by all positive divisors. This changes a primitive fiber only at m=1, by at most two pairs. Its other hypothesis is the classical divisor-function bound. The open part remains the uniform primitive count. [One-file reduction](Erdos943.erdos_943.R2.lean) · [Official checker verdict](official-reduction-verdict.json)

One can equivalently require C(g,m) ≪ε,A m^ε for every fixed A and 1≤g≤m^A. The forward implication follows by rescaling ε. Conversely, given ε>0 use A≥1/ε. If g>m^A the trivial C(g,m)≤m≤g^ε suffices. Dependence on g matters. If g is divisible by every prime ≤m then all positive coprime pairs are allowed and C(g,m)=φ(m) for m>1. Chojecki gives 12=8+4 as an example where dividing by the gcd fails to preserve powerful summands. [Erdős 943, §4](https://www.ulam.ai/research/erdos943.pdf)

## A bound for the contribution of large common factors

For an integer u>0, factor u=sU by putting in s exactly its primes of exponent one. Then s is squarefree, U is powerful, and (s,U)=1. In a pair counted by C(g,m), the two extracted weights s,t are coprime squarefree divisors of rad(g). The resulting equation is sU+tV=m with (sU,tV)=1. Restricting to these factorizations is bijective. Dropping the coprimality restrictions gives an upper bound.

For fixed positive s,t≤m let R(s,t;m) count positive powerful pairs U,V satisfying sU+tV=m. Uniformly in the weights,
```
R(s,t;m) ≪ε m^ε (m²/(st))^(1/5).
```
Here is a proof using only the divisor bound for an imaginary quadratic norm and a tail estimate. Write U=x²b³ and V=y²c³ with b,c squarefree. For fixed b,c put A=sb³ and B=tc³. Both are at most m when there is a solution. Write AB=h²D with D squarefree. The equation maps injectively to (Ax)²+D(hy)²=Am. There are at most 6τ(Am) solutions, uniformly in D, via principal ideals of norm Am and the at most six units. As Am≤m², this is Oε(m^ε). [Norm-count lemma and proof](https://www.ulam.ai/research/erdos943.pdf)

Put L=(m²/(st))^(1/5), K₁=m/(sL²) and K₂=m/(tL²), so K₁K₂=L. If both Kᵢ≥1, the b≤K₁,c≤K₂ rectangle contributes Oε(m^ε L). Outside it, the b>K₁ contribution is at most Σ √(m/s)b^(-3/2) ≪ √(m/s)/√K₁ = L, since each first summand forces the second. The other tail gives the same estimate. If K₁<1, the entire first-coordinate sum is O(√(m/s))=O(L), and likewise for K₂<1.

Summing the weight bound over disjoint squarefree s,t supported on g gives
```
C(g,m) ≪ε m^(2/5+ε) ∏_{p|g} (1+2p^(-1/5)).
```
Each prime is unused or assigned to exactly one coordinate. The product is Oδ(g^δ) for every δ>0, by splitting off the finitely many small primes. Consequently the positive representations with gcd at least G, 1≤G≤n, satisfy
```
#{a+b=n : a,b>0 powerful, gcd(a,b)≥G} ≪ε n^ε (n/G)^(2/5).
```
Use the exact decomposition and absorb the number of divisors, product and small powers into n^ε by assigning smaller exponents. At G=1 this recovers the published 2/5 exponent. The weight uniformity and explicit gcd cutoff describe which representations remain when seeking an improvement. The estimates in this section are conventional proofs. [Published unweighted bound](https://www.ulam.ai/research/erdos943.pdf)
