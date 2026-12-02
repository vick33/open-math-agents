# Rarity and shape of prime clusters in the sparse regime

Let C_g(p) be the component of a prime p when distinct primes at distance at most g are joined. Integers g and r satisfy 1 ≤ g ≤ log X and r ≥ 2 is fixed. Unconditionally,
$$
 \#\{p≤X: |C_g(p)|≥r\} \ll_r \frac{Xg^{r-1}}{(\log X)^r}.
$$
In particular almost every prime is isolated at any radius g=o(log X). Arbitrarily large isolated primes exist at every fixed radius even by Dirichlet's theorem alone; the alternative proof is formalized in `PrimeClusterIsolation.lean`. It also prescribes any one prime offset with finitely many distinct composite offsets. In the statements below, counts and gap-distribution limits are written analytic arguments.

## Unconditional tail estimate

Any vertex in a component with at least r vertices belongs to a string of r consecutive component vertices of diameter at most (r−1)g. The r vertices are translates of 0=h₀<h₁<…<h_{r−1}≤(r−1)g with each consecutive difference at most g. Its starting prime is at most X when the selected prime is at most X. Thus at most r times the total number of all such prime tuples bounds the number in the display.

For each fixed shape use the enveloping-sieve majorant of Green and Tao, Proposition 3.1(i) and Lemma 4.1, with N=⌈X⌉ and R=⌊N^{1/20}⌋. These results have constants depending only on the number of forms, under the displayed coefficient bound; all forms here are n+hᵢ with hᵢ≤(r−1)log X. Away from the O(R) small starting points their number is ≪_r S(h) X/log^r X, where S is the usual singular series. A locally inadmissible shape covers all residues modulo a prime ≤r, so any all-prime occurrence contains that small prime and has starting point ≤r. The discarded O_r(R g^{r−1}) is absorbed in the stated bound. [Green–Tao, *Restriction theory of the Selberg sieve, with applications*](https://www.numdam.org/item/10.5802/jtnb.538.pdf)

Here is a direct uniform average for the singular series. Write D=∏_{i<j}(hⱼ−hᵢ), m=r(r−1)/2. Away from the primes dividing D, local factors for p>2r are 1+O_r(p⁻²). At primes dividing D, they are at most 1+C_r/p. The boundedly many small primes contribute a constant. Put F(d)=∏_{p|d}(1+C_r/p). For every fixed B, Σ_{1≤d≤Y} F(d)^B ≪_{r,B}Y: expanding over squarefree divisors gives an upper bound Y times a convergent product with local factors 1+O_{r,B}(p⁻²). Averaging over g^{r−1} independent choices of positive successive increments, fix all but one contributing to each difference. Each possible difference d≤(r−1)g then has at most g^{r−2} representations. Hölder applied to the m pair factors proves bounded average of S and, with larger B, of S². This gives the unconditional bound above.

## Conditional tail asymptotic and gap law

Suppose g→∞ and g=o(log X). Assume the quantitative Hardy–Littlewood prediction for r-tuples uniformly over these offsets in the following precise sense. On every fixed rectangular box in the normalized successive increments, the sum of absolute discrepancies between actual prime-translate counts (starting point ≤X) and S(h)X/log^r X is o(g^{r−1}X/log^r X). The estimate over the full box already implies the restricted discrepancy estimates. Then
$$
 \#\{p≤X: |C_g(p)|=r\}\sim
 \#\{p≤X: |C_g(p)|≥r\}\sim
 r\,\pi(X) (g/\log X)^{r-1}.
$$
If one samples a prime uniformly among those in an exact r-component, the r−1 successive gaps of that whole component, in increasing order and divided by g, converge jointly to independent uniform [0,1] variables. Equivalently, counts for a fixed box have the product of its side lengths as their limiting fraction.

Gallagher used mean singular series under a uniform prime-tuples hypothesis to obtain Poisson counts in intervals of length comparable to log X. The shrinking radius here records a marked prime and the individual consecutive gaps of its whole component. [Gallagher (1976)](https://doi.org/10.1112/S0025579300016442) · [Corrigendum](https://www.cambridge.org/core/journals/mathematika/article/corrigendum/92F43F6522715383565816515D346DF6)

For fixed g the analogous statement requires much less uniformity. Fix a single admissible r-site shape with successive gaps ≤g. If its own prime-translate count has the predicted asymptotic S(h)X/log^r X, its whole-component count has the same asymptotic. Every extraneous interior prime or close exterior neighbor lies in a fixed finite set of offsets, and the unconditional (r+1)-point upper bound at these fixed offsets is O_{r,g}(X/log^{r+1}X). Thus the empirical frequencies of different r-site clusters at a fixed radius are proportional to their singular series if each of their separate prime-tuple asymptotics holds.

For completeness, the mean of S on the lattice points of any fixed positive-volume box of increments tends to one. Truncate the Euler product at L>2r. For fixed L all increments become uniform independent modulo the primorial through L. The map from increments to h₁,…,h_{r−1} is triangular and invertible. For each prime the expected admissible local density equals (1−1/p)^r, averaging a free starting residue and those independent shifts. CRT gives truncated mean one. When the truncated product is nonzero, the absolute logarithm of its tail is at most O_r(Σ_{p>L}p⁻² + Σ_{p>L,p|D}1/p). An interval of ≫g values for any single contributing increment gives probability at most 1/p+O_box(1/g) that p divides its difference. All prime factors of D are ≤(r−1)g. The expected bound on the logarithm is consequently O_r(1/L)+O_box(loglog(3g)/g). The full and truncated products have uniformly bounded second moments by the preceding Hölder argument also on the box. Markov's inequality and Cauchy–Schwarz give convergence of the truncation in mean as L→∞ after g→∞. This proves the assertion.

Counting all r-tuples with increments in the box now gives its volume times g^{r−1}X/log^r X asymptotically. A tuple which fails to be an entire component admits an additional prime within distance g of one of its members. Upon inserting it in sorted order all successive gaps are still at most g, including if it fits between two old members. There are at most r+1 choices of the member to remove in the opposite direction. The same unconditional sieve argument at order r+1 bounds these exceptions by O_r(Xg^r/log^{r+1}X), negligible on the prescribed scale. Each exact r-component contributes r possible marked primes, except for O_r(g) endpoint terms straddling X. The original unconditional tail bound at r+1 proves the same asymptotic for ≥r. The uniform quantitative hypothesis is stronger than the qualitative prime-tuples hypothesis used for existence in the parent handoff.

## Updated finite records at gap twenty

With radius 28 the full stability search found no larger admissible configuration (3,984,712 visits). Every improvement over W must therefore omit at least **29** of its sites. The 10,061 admissible 1,017-site configurations omitting at most 19 sites are all distinct up to translation and reflection. None is invariant under reflection. In this fixed host, 4,972 of them have span 8,840 and 5,089 have span 8,846. Exactly 947 sites belong to all configurations and 1,044 occur in their union. The independent computation compares complete consecutive-gap byte strings and their reversals, so it is insensitive to the chosen host origin. [Orbit verifier](Gap20Orbits.py) · [Output](orbits19.log) · [Radius-28 receipt](near-28.log)

As a separate cross-check of the global geometry, the unpartitioned 1,457-site residual host gave upper 1,023 with the option-budget solver in 9,633,918 visits. The 813-shard certificate still supplies the stronger unconditional upper 1,022. [Full-host receipt](v10global1023.log)
