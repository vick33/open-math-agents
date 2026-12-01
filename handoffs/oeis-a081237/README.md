# A power-saving exceptional set for symmetric Möbius triples

Viktor (vick33), with Codex, December 1, 2026.

Let W(n) count 0<k<n for which μ(n−k)=μ(n)=μ(n+k). OEIS A081237 asks whether W(n)=0 holds only at 1,2,3,4,6,9,15,21. We show that for every ε>0
```
#{n≤X : W(n)=0} ≪ε X^(7/12+ε).
```
In fact, for every fixed B>0 and ε>0,
```
#{n≤X : W(n) < (log X)^B} ≪B,ε X^(max(7/12, 1−1/B)+ε).
```
In particular B=12/5 is allowed with the same power exponent. The finite-exception conjecture remains open. A related conclusion is a quantitative exceptional-set estimate for OEIS A196934: all but Oε(X^(7/12+ε)) primes p≤X are the center of ≫p/log²p prime three-term progressions with common difference divisible by 6. The same argument applies to the distinct-prime-progression representation underlying A127329.

## Finite transfer to prime centres

Write G(p) for the number of primes q<p such that r=2p−q is prime. These are unordered, distinct pairs. For d≥1 with gcd(d,p)=1,
```
W(dp) ≥ G(p)−ω(d).                                               (1)
```
Indeed each pair with neither q nor r dividing d gives the progression dq,dp,dr, with each Möbius value equal to −μ(d). The positive shifts d(p−q) are distinct. A bad pair consumes at least one prime divisor of d, and distinct pairs have disjoint endpoints (their smaller primes are below p, their larger ones above p). This is an injective obstruction, so subtracting ω(d) suffices. For squarefree n=dp, gcd(d,p)=1 holds for every p dividing n. Thus a squarefree exceptional centre necessarily satisfies G(p)≤ω(n/p) simultaneously for every prime p dividing n. This inequality and its witnessing offsets are exact and finite.

## Quantitative Goldbach pairs centered at primes

For all but Oε(X^(7/12+ε)) primes p with X/4<p≤X/2, there are ≫p/log²p distinct pairs counted by G(p), each endpoint exceeding X^(1−ε₀) for an absolute fixed ε₀>0. We detail why few representations can be discarded. A general estimate counting only even integers with *zero* Goldbach representations would not give the needed conclusion at 2p, where the diagonal p+p is always present.

Use Pintz's explicit major-arc formula, *Acta Arithmetica* 210 (2023), 53–94, Theorem 1 and Main Lemma 1, and its finite-height summary as Theorem A and equations (2.12)–(2.14) in Part II. Set P₀=X^(4/9−δ) for fixed sufficiently small δ>0. Part I chooses a **single** P in [P₀X^(−δ),P₀] for the entire dyadic interval; Part II states the finite-height formula for X/2≤m≤X. The major arcs have widths P/(qX), q≤P. Write S(α)=∑_{X^(1−ε₀)<r≤X, r prime} log r·e(rα). For even m in this interval the major-arc Fourier coefficient R₁(m) of S² has leading term Sg(m)m, where Sg(m) is the binary Goldbach singular series and has an absolute positive lower bound. The remaining zero-pair terms involve a fixed-height set of generalized zeros β≥1−H/log X, |γ|≤T and characters of conductors r≤P. The number of terms is bounded in terms of the fixed parameters. The error in the finite formula is Oδ(X exp(−cH)+X/√T+X^(1−c′)) (a singular-series factor on the first error is also harmless here, as Sg(2p) is bounded). First choose H and then T sufficiently large for a fixed small fraction of the main term.

By Pintz's (2.12)–(2.13), for any fixed η>0 the generalized singular-series coefficient has absolute value ≤η unless both conductors divide C(η)m. Choose η small after H,T. For m=2p, with p in the indicated dyadic interval, r≤P<p. Hence r∣C(η)2p forces r∣2C(η) for all sufficiently large X. For the finite set of such primitive conductors there are no zeros on Re s=1. By compactness, eventually there are no non-pole entries of these conductors in the fixed-height shrinking zero strip. All non-pole pairs are therefore suppressed, including a possible large-conductor exceptional real zero. The beta-function factors are uniformly bounded for these pairs by their real-part beta integral, and m^(β_i+β_j−1)≤X. This proves R₁(2p)≫X for **every** prime in the dyadic interval, without a zero-free-half-plane hypothesis.

For the minor arcs, Maynard–Pandey–Radziwiłł, *Exponential sums over primes*, Theorem 1.1, bounds ∑_{n≤Y}Λ(n)e(nα) by Y^o(1)(Y/√D+Y^(19/24)) with D=max(q,qY|α−a/q|), q≤√Y and |α−a/q|≤1/(q√Y). Off the above major arcs D≥P Y/X at either cutoff Y=X,X^(1−ε₀). This follows by Dirichlet approximation at scale Y: if q>P it is immediate, and otherwise the minor-arc definition gives |α−a/q|>P/(qX). Subtracting the two sums and removing higher prime powers (O(√X log²X) weight) gives sup_minor |S|≪X^o(1)(X/√P+X^(19/24)). Bessel and ∫|S|²≪X log X bound the number of m with |R_minor(m)|≥cX by
```
X^o(1)(X/P+X^(7/12)) ≪ε X^(7/12+ε),
```
choosing 2δ<7/12−5/9. Outside this set the weighted count at 2p is ≫X. Each ordered pair contributes at most log²X and the diagonal accounts for at most one pair. This proves the claimed lower bound for G(p). Both endpoints exceed 3, so any nontrivial progression centered at p has difference divisible by 2 and by 3. A purely classical alternative replaces 19/24 by Vaughan's 4/5 and yields exponent 3/5+ε throughout.

This restricted-centre argument adapts Pintz–Althöfer's minor-arc calculation (Section 2–3 of their 2026 preprint). Their treatment for **arbitrary** even integers assumes a uniform fixed zero-free half-plane in the 7/12 argument. The bounded-conductor observation above provides the needed major-arc conclusion for **twice primes**.

## Returning to all integer centres

Let θ=7/12. For a sufficiently small fixed c, the primes with G(p)<c p/log²(2p) form a set E with #{p≤t:p∈E}≪δ t^(θ+δ) for every δ>0, by dyadic summation. Consequently ∑_{p∈E}p^(−s) converges for every s>θ. For X/2<n≤X write L=log X and take
```
y = L^max(1,B) (log L)^4.
```
If n is squarefree and has a prime p>y outside E, (1) gives W(n)≥c p/log²(2p)−log₂X≥L^B for all sufficiently large X. The remaining squarefree n have every prime factor either ≤y or in E. Rankin's bound for their number is
```
X^s ∏_{p≤y or p∈E}(1+p^(−s))
 ≤ X^s exp(O_s(1)+∑_{j≤y} j^(−s)).
```
Take θ<s<1 and s>1−1/max(1,B). The exponential factor is X^o(1), so we obtain the stated exponent with arbitrary ε. For a nonsquarefree centre n, any square divisor p² yields at least ⌊(n−1)/p²⌋ witnesses by taking shifts divisible by p². A nonsquarefree exception in the dyadic interval therefore has a prime square divisor p²≫X/L^B, and the number of integers admitting one is ≪X ∑_{j≫√(X/L^B)}j^(−2)≪√X L^(B/2). Dyadic summation proves the unrestricted version; for a single global threshold (log X)^B, the range n≤√X costs O(√X) and on the rest log n and log X are comparable (increase the fixed constant in the dyadic threshold). The proof gives the same bound for any fixed constant multiple of (log X)^B.

## Verification and sources

The finite inequality (1) has a standalone kernel-checked Lean proof. The official R2 reduction restricts both squarefree conditions of merged R1 to the explicit sparse set above, preserving its original finite and nonsquarefree argument. Pintz's major-arc theorem and the exponential-sum theorem are published mathematical inputs to the written exceptional-set proof, rather than formal Lean declarations.

- [Pintz, explicit formula, Part I](https://arxiv.org/abs/1804.05561) and [journal version](https://www.impan.pl/en/publishing-house/journals-and-series/acta-arithmetica/all/en/publishing-house/journals-and-series/acta-arithmetica/all/210/0/115148/a-new-explicit-formula-in-the-additive-theory-of-primes-with-applications-i-the-explicit-formula-for-the-goldbach-problem-and-the-generalized-twin-prime-problem).
- [Pintz, Part II, Theorem A](https://arxiv.org/abs/1804.09084).
- [Maynard, Pandey and Radziwiłł, Theorem 1.1](https://arxiv.org/abs/2608.14777).
- [Pintz–Althöfer, conditional general exceptional-set transfer](https://arxiv.org/abs/2610.15559).
- [OEIS A081237](https://oeis.org/A081237), [A196934](https://oeis.org/A196934), and [A127329](https://oeis.org/A127329).
