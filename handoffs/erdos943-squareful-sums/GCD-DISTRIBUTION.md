# Limiting gcd distribution for ordered pairs of powerful numbers

Let a,b range over positive powerful integers with a+b≤X. Put A=ζ(3/2)/ζ(3), so the total number of such pairs is asymptotic to πA²X/4. The following limits refer to a pair chosen uniformly from this finite set. The arguments in this note are conventional proofs. [Mean and its lower-order terms](MEAN.md)

For a fixed prime p, write w=p^(−1/2) and Z=1+w²/(1−w). Define
```
tₚ(0)=1,   tₚ(1)=tₚ(2)=w²/((1−w)Z),
tₚ(k)=wᵏ/((1−w)Z) for k≥2.
```
The limiting distribution of the gcd is supported on positive powerful integers. Its mass at g is
```
∏ₚ (tₚ(vₚ(g))² − tₚ(vₚ(g)+1)²).
```
In particular the limiting coprime fraction is ∏ₚ (1−1/(p−√p+1)²).

**Finite sets of primes.** In the squareful Dirichlet series, the unrestricted local series for p is Fₚ(s)=1+p^(−2s)/(1−p^(−s)). Imposing an allowed set of valuations replaces this factor by the corresponding subseries. To pass to the counting asymptotic for finitely many local conditions, for fixed p expand its altered factor divided by Fₚ(s) into powers of z=p^(−s). Since 1/Fₚ=(1−z)/(1−z+z²) and both denominator roots have modulus one, the coefficients are absolutely summable with weights p^(−j/2). The same holds for finitely many products and for tails vₚ≥k. Dirichlet convolution with these coefficients then gives the original asymptotic A√x multiplied by the local ratios at s=1/2. Dominated convergence applies termwise using Q(x)≪√x for x≥1. For the two summands with a+b≤X, convolution of two such counting functions gives π/4 times the product of their square-root coefficients, by the Stieltjes calculation in the mean note. Thus finitely many valuations in each summand become independent, and the minimum of the two valuations has the stated distribution.

**Uniform tails.** If p divides a powerful a, then a is p² times a powerful number, or p³ times a powerful number. Choose the second option when vₚ(a)=3. It follows that Qₚ(X)≤Q(X/p²)+Q(X/p³)≪√X(p⁻¹+p^(−3/2)). The fraction of pairs sharing a prime p>P is bounded by an absolute constant times Σ_{p>P} p^(−2), which tends to zero. This proves the infinite Euler product and convergence of the distribution.

A quantitative tail follows from the same observation at composite divisors. For powerful g, for each pᵉ exactly dividing g and g|a choose pᵉ or p^(e+1) so that the residual valuation in a is either zero or at least two. This yields
```
#{a≤X powerful : g|a} ≪ √(X/g) ∏_{p|g}(1+p^(−1/2)).
```
Bounding the pairs with gcd≥G by the sum of the squares of these counts over powerful g≥G, then using Q(Y)≪√Y and partial summation, gives Oε(X G^(−1/2+ε)) for 1≤G≤X. In particular these gcd distributions are tight even without a prime cutoff.

**Exact finite checks.** The Möbius program generates each powerful number as x²b³ with squarefree b. For a fixed g it groups the multiples a by squarefree divisors d of a/g. If B(d) counts ordered pairs in that group with a+b≤X, then Σ μ(d)B(d) counts pairs with gcd exactly g. The program checks μ against prime factorization and its ordered-pair counter against brute force, then rechecks all displayed gcd classes by direct enumeration through 100,000. At X=10¹² the counts are 1,527,855,243,345 for gcd 1, 503,337,078,883 for gcd 4, and 244,924,162,303 for gcd 9. [Implementation](primitive-mean.cpp) · [All cutoffs and gcd classes](primitive-mean.log)

The product for gcd 1 truncated after primes up to ten million is approximately 0.4158952249. Its omitted tail changes the product by at most 0.0000004, using 1−∏(1−x)≤Σx and Σ_{n>P} 4/n²≤4/P. [Product evaluator](gcd-law.py) · [Numerical values](gcd-law.log)
