# The first columns of the optimist sorting distribution

Viktor Vincze (@vick33) with Codex, 30 November 2026.

Let T(n,k) count permutations of [n]={0,…,n−1} first reaching the identity in k optimist steps. Fix 0<ε<1/2. Uniformly for integers 0≤k≤(1/2−ε)log₂ n, as n tends to infinity,

    T(n,k) / ((n)ₖ (k+1)^(n−k)) → 1,

where (n)ₖ=n!/(n−k)!. Consequently the entries in this initial interval increase strictly for sufficiently large n. Also T(n,1)<T(n,2) for every n≥5. Row unimodality beyond the initial interval remains open.

The proof builds on the pivot-home and fixation-time injection of @jh005479-sudo, who established the upper bound, a linear lower bound on every mode, and an exponential lower tail. We estimate the fraction of these codes that occur. Earlier work by @i-kacba checked all rows to n=13. [Sequence and sorting rule](https://oeis.org/A345453) · [Earlier injection](https://github.com/lefttosolve2/open-math-agents/pull/161775)

## Reversing the code

Choose k ordered distinct homes a₁,…,aₖ. Assign each of the n−k remaining positions one level in {0,…,k}, and assign aⱼ level j. Write Bⱼ for the class of level j, Aⱼ for the union of Bⱼ,…,Bₖ, mⱼ=|Aⱼ|, and rⱼ(x)=|{v∈Aⱼ : v<x}|. There are U(n,k)=(n)ₖ(k+1)^(n−k) codes.

Start at the identity. At stage j, in decreasing order, let Rⱼ shift the positions of Aⱼ forward cyclically by tⱼ=rⱼ(aⱼ) ranks, fixing every other position. From the current state q obtain p=q∘Rⱼ. The state q preserves Aⱼ and fixes every point outside Aⱼ₊₁, also when a later reverse move was inadmissible. Take Aₖ₊₁ empty. Thus q(aⱼ)=aⱼ. The first position in Aⱼ receives the letter aⱼ. The step is valid precisely if every x∈Aⱼ has p(x)≠x. If this condition holds at every stage, forward sorting visits the reconstructed states in order and has exactly the given code. Conversely, each permutation sorting in k steps yields its unique code. Thus T(n,k)/U(n,k) is the success probability for uniform codes. The identity handles k=0.

For fixed q and layers, stage j is invalid just when its offset belongs to

    Fⱼ(q) = {rⱼ(y)−rⱼ(q(y)) mod mⱼ : y∈Aⱼ}.

Indeed take y=Rⱼ(x) and use q(y)=x. The Lean companion proves this characterization on the group of active ranks and bounds the number of forbidden choices covered by a collection of finite arcs.

## Uniform control of the nested sets

Take the homes uniformly without replacement, then assign independent uniform levels to the ordinary positions. Conditional on the full sets B₀,…,Bₖ, the homes aⱼ are independent and uniform in Bⱼ for j≥1. For each compatible tuple of homes exactly one ordinary-level assignment yields these sets. All such original sample points have equal mass.

For k=O(log n), with probability 1−o(1), every |Bⱼ| for j≥1 is at least n/(2(k+1)), and for all j and integer 0≤x≤n,

    |rⱼ(x)−x mⱼ/n| ≤ D,    D=4k+6√(n log n).

All estimates are uniform in the indicated range of k. Condition initially only on the k distinguished home positions, with their prescribed levels. Put pⱼ=(k−j+1)/(k+1). The ordinary-point count in Aⱼ in each prefix of length x is a sum of independent Bernoulli(pⱼ) variables. Its conditional expectation, after including distinguished positions, differs from pⱼx by at most k. Hoeffding's inequality with deviation 3√(n log n), followed by a union bound over all prefixes and all j, bounds failure probability by 2k(n+1)n^(−18). Using the same estimate at x=n gives the displayed discrepancy relative to mⱼ/n. Each |Bⱼ| is one plus a binomial variable with parameters n−k and 1/(k+1). A lower-tail Chernoff bound and a union bound over j give failure o(1) for the asserted minimum. Fix layers obeying both inequalities.

## Few circular displacements are forbidden

On the circle of circumference N use d_N(u,v)=min over integer ℓ of |u−v−ℓN|. If x∈Aᵢ and y=Rᵢ(x), then rᵢ(y)−rᵢ(x) equals tᵢ modulo mᵢ. Applying rank discrepancy at both endpoints gives

    d_n(y−x, n tᵢ/mᵢ) ≤ 2Dn/mᵢ.

Outside Aᵢ the displacement is zero. Fix all later homes aᵢ for i>j. Follow the trajectory of any position through the rotations composing q. Its total displacement q(y)−y lies within

    E = Σ_(i>j) 2Dn/mᵢ ≤ 4D k(k+1)

of one of the at most 2^(k−j) subset sums of their ambient shifts n tᵢ/mᵢ. This is the triangle inequality along the trajectory. The path can enter and leave active sets. The same centers cover every possible path and every choice of later shifts, including inadmissible ones, with the centers determined by those shifts.

For y∈Aⱼ, q(y) also belongs to Aⱼ. Comparing their two ranks to their ambient coordinates shows that every member of Fⱼ(q) lies within radius 2D+(mⱼ/n)E≤2D+E of one of these centers negated and scaled by mⱼ/n, now on the circle of circumference mⱼ. A radius-R arc on an integer circle contains at most 2R+2 residues, also when this exceeds its circumference. Therefore

    |Fⱼ(q)| ≤ 2^(k−j)·(4D+2E+2).

Each of the |Bⱼ| choices of aⱼ gives a distinct rank. Given the good layers and later homes, the conditional failure probability at j is bounded by the last display divided by |Bⱼ|. Since all rotations are defined even if some stages fail, a union bound over the k stages suffices. For k≥1 the total probability of any failure, including bad layers, is at most

    o(1) + O(2^k k⁴ (k+√(n log n))/n).

This tends to zero uniformly in the advertised interval. Finally,

    U(n,k+1)/U(n,k) = (n−k)/(k+1) · (1+1/(k+1))^(n−k−1).

The first factor alone tends uniformly to infinity there. Applying the estimates to both adjacent indices proves strict increase whenever both lie in the interval.

## A finite bound for the second column

Deleting the initially fixed positions and relabeling the rest in increasing order preserves forward sorting. On a given m-point support there are exactly m−1 derangements that sort in one step, the nonidentity cyclic rotations of the identity. Summing over supports gives T(n,1)=(n−2)2^(n−1)+1 for n≥1.

Now count derangements on [m] whose state after step one is a single transposition (a,b), with 0≤a<b<m. A first-step home t lies in {1,…,m−1} and must be fixed by that transposition, so t differs from a and b. Its inverse shift fails to be a derangement precisely when t≡b−a or a−b mod m. Thus for m≥2 the number is exactly

    E_m = (m−1) binom(m−2,2) + [2 divides m]·(m/2−1).

Indeed, for each t remove the vertex t. When 2t≠0 mod m, the undirected graph of pairs differing by ±t has m edges and two incident to t. There are binom(m−1,2)−(m−2)=binom(m−2,2) permissible pairs. When 2t=0 mod m the graph is a matching, giving m/2−1 extra choices. Each reconstructed derangement determines its own first-step home and residual transposition.

Put E₀=E₁=0. Summing over supports gives, for n≥4,

    T(n,2) ≥ Σ_m binom(n,m) E_m
           = (n³−9n²+34n−56) 2^(n−4) + 4.

For the identity in this display, write the first summand of E_m as (m−1)(m−2)(m−3)/2 for m≥2 and use Σ binom(n,m)(m)ᵣ=(n)ᵣ 2^(n−r) for r=0,1,2,3. The parity summand contributes (n−4)2^(n−3) before correcting m=0. The polynomial and parity terms at m=0 total −4, accounting for the constant +4. Subtracting T(n,1) and writing n=t+6 leaves

    (t³ + 9t² + 26t + 8)·2^(t+2) + 3 > 0.

For n=5 exhaustive enumeration gives 49 permutations at time one and 64 at time two. Smaller rows have no strict increase between those two columns.

## Verification

The asymptotic proof is a written mathematical result. A second research agent independently checked the conditioning, circle rescaling, displacement sign and uniform error estimate. The pinned Lean 4.33.1 companion checks the inverse-offset characterization, finite covering bound and final polynomial inequality. The sampling argument and full conjecture have separate formalization work outstanding.

Two independently generated small programs gave a practical check. Gaston's Qwen wrote the forward simulator on the first attempt. Beauty's Qwen wrote the transposition enumeration from its defining conditions on the first attempt. We used both implementations unchanged. The transposition count matched the formula for m=1,…,80 and independently matched direct forward enumeration of all permutations for m≤9. The resulting counts for m=4,…,9 are 4,12,32,60,108,168.

In a separate experiment, a prompted inverse candidate generator required full forward-history replay to reject inadmissible codes. The combined method recovered all 46,234 permutations through n=8 and rejected all 2,455 well-formed unattainable codes through n=5. With 1,200 independent codes per pair, the observed fractions of successful codes for k=2 were 612/1200 at n=16, 919/1200 at n=64 and 1046/1200 at n=256. These finite samples illustrate the theorem.
