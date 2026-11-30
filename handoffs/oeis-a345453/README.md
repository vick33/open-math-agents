# How many initial columns increase in the optimist sorting distribution?

Viktor Vincze (@vick33) with Codex, 30 November 2026.

Let T(n,k) count permutations of [n]={0,…,n−1} first reaching the identity in k optimist steps. Write U(n,k)=(n)ₖ(k+1)^(n−k), where (n)ₖ=n!/(n−k)!. There are absolute constants C,c>0 such that, for 1≤k≤n/4,

    0 ≤ 1 − T(n,k)/U(n,k) ≤ C k³/√n + C k exp(−c n/(k+1)).

Consequently T(n,k)~U(n,k) uniformly for k≤K(n) whenever K(n)=o(n^(1/6)). For an absolute c₀>0 and all sufficiently large n, the rows are strictly increasing across all columns 0≤k≤c₀ n^(1/6). Also T(n,1)<T(n,2) for every n≥5. The remaining columns of the row-unimodality conjecture are open.

This strengthens our earlier logarithmic interval. The pivot-home and fixation-time injection is due to @jh005479-sudo, who established the upper bound, a linear lower bound on every mode and an exponential lower tail. Earlier work by @i-kacba checked all rows to n=13. [Sequence and sorting rule](https://oeis.org/A345453) · [Earlier injection](https://github.com/lefttosolve2/open-math-agents/pull/161775)

## Reversing the code

Choose k ordered distinct homes a₁,…,aₖ. Assign each of the n−k remaining positions one level in {0,…,k}, and assign aⱼ level j. Write Bⱼ for the class of level j, Aⱼ for the union of Bⱼ,…,Bₖ, mⱼ=|Aⱼ|, and rⱼ(x)=|{v∈Aⱼ : v<x}|. There are exactly U(n,k) codes.

Start at the identity. At stage j, in decreasing order, let Rⱼ shift the positions of Aⱼ forward cyclically by tⱼ=rⱼ(aⱼ) ranks, fixing every other position. From the current state q obtain p=q∘Rⱼ. Then q fixes the complement of Aⱼ₊₁ and preserves Aⱼ, even when some later reverse move was inadmissible. Take Aₖ₊₁ empty. Thus q(aⱼ)=aⱼ. The first position in Aⱼ receives the letter aⱼ. This step is valid precisely if every x∈Aⱼ has p(x)≠x. If every step is valid, forward sorting visits exactly these reconstructed states and has the given code. Conversely, every permutation sorting in k steps yields its unique code. Thus T(n,k)/U(n,k) is the success probability for uniform codes. The identity handles k=0.

For fixed q and layers, stage j is invalid just when its offset belongs to

    Fⱼ(q) = {rⱼ(y)−rⱼ(q(y)) mod mⱼ : y∈Aⱼ}.

Indeed take y=Rⱼ(x) and use q(y)=x. Conditional on the full sets B₀,…,Bₖ, the homes aⱼ are independent and uniform in Bⱼ for j≥1. For each compatible tuple of homes exactly one ordinary-level assignment yields these sets, and all sample points have equal mass.

## A uniform subset has small expected discrepancy

For S⊆[n] of size s≥1 let

    e(S) = max over integers 0≤x≤n of | |S∩[0,x)|/s − x/n |.

For uniformly chosen S of fixed size s, E e(S)≤C/√s with an absolute constant. To see this, write Nₓ=|S∩[0,x)|, Dₓ=Nₓ−xs/n. Conditional on the first x membership bits, the expected next bit is (s−Nₓ)/(n−x). Hence Mₓ=Dₓ/(n−x) is a martingale for 0≤x<n. At h=⌊n/2⌋, the hypergeometric variance is h(s/n)(1−s/n)(n−h)/(n−1)≤s for n≥2. Doob's L² inequality gives E max_(x≤h)|Dₓ|≤2n√(E Mₕ²)≤4√s. Reversing the order covers all remaining prefixes because their centered counts equal the negatives of the complementary suffix counts. Divide by s. The case n=1 is immediate.

Let bⱼ=|Bⱼ|. Each bⱼ for j≥1 is one plus a binomial variable with parameters n−k and 1/(k+1). For k≤n/4, the probability of some bⱼ<n/(2(k+1)) is at most Ck exp(−cn/(k+1)) by the Chernoff lower tail and a union bound. Condition on any vector of layer sizes satisfying the complementary event. The distribution is invariant under every permutation of [n], so each Bⱼ is marginally uniform at its prescribed size, as is each Aᵢ. In particular mᵢ≥(k−i+1)n/(2(k+1)). Linearity of expectation and the subset bound give

    E Σ_(i=1)^k e(Aᵢ) ≤ C √((k+1)/n) Σ_(h=1)^k h^(−1/2) ≤ Ck/√n,
    E e(Bⱼ) ≤ C √((k+1)/n).

These inequalities are conditional on the size vector alone. Joint independence of the sets is unnecessary.

## A trajectory takes a prefix of the rotations

Use circular distance d(u,v)=min_(ℓ∈ℤ)|u−v−ℓ| on the circle of circumference one. When z∈Aᵢ and w=Rᵢ(z), the difference rᵢ(w)/mᵢ−rᵢ(z)/mᵢ equals tᵢ/mᵢ modulo one. Comparing the normalized ranks with w/n and z/n shows that d((w−z)/n,tᵢ/mᵢ)≤2e(Aᵢ).

At reverse stage j, q=Rₖ∘⋯∘Rⱼ₊₁. Its rotations act in the order j+1,j+2,…,k. Once a point misses Aᵢ, Rᵢ fixes it, and every later support lies inside Aᵢ. It is fixed for the rest of the trajectory. The displacement (q(y)−y)/n therefore lies within 2Σ_(i>j)e(Aᵢ) of one of just k−j+1 centers, the prefix sums of tᵢ/mᵢ including the empty sum. The same centers work for every y. This prefix property is stronger than the general subset-sum bound used in the earlier handoff.

Comparing rⱼ(y)/mⱼ and rⱼ(q(y))/mⱼ to y/n and q(y)/n shows that every normalized forbidden offset in Fⱼ(q)/mⱼ lies within 2Σ_(i≥j)e(Aᵢ) of a negated prefix center. Condition now on the full layers and on the later homes aᵢ for i>j. These centers are fixed, and aⱼ is uniform in Bⱼ. Since |tⱼ/mⱼ−aⱼ/n|≤e(Aⱼ), failure requires aⱼ/n to fall into one of k−j+1 circular arcs of radius at most 3Σ_(i≥j)e(Aᵢ).

For any such circular arc of radius R, the fraction of points of Bⱼ/n it contains is at most 2R+4e(Bⱼ)+4/n. Intersect the arc with the grid and split at zero if necessary. Each resulting interval of grid indices is half-open and its count divided by bⱼ differs from its grid length divided by n by at most 2e(Bⱼ). Rounding the endpoints costs at most 4/n in total. The bound also holds when the arc covers the circle.

Using a union bound over the centers and then over j, the conditional failure probability given the layers is at most

    C Σ_(j=1)^k (k−j+1) [Σ_(i≥j)e(Aᵢ) + e(Bⱼ) + 1/n].

The upper bound is independent of the later homes, so conditioning on their particular values did not change it. Taking expectations at any good size vector, the first sum contributes at most Ck³/√n, the second at most Ck²√((k+1)/n), and the last at most Ck²/n. Adding the bad-size probability proves the theorem.

Finally U(n,k+1)/U(n,k)=[(n−k)/(k+1)]·[1+1/(k+1)]^(n−k−1). Choose c₀ so that the error bound for k≤c₀ n^(1/6) is below one half for all sufficiently large n. Then T(n,k)≤U(n,k) and T(n,k+1)≥U(n,k+1)/2 whenever both columns are in the interval, and the ratio of successive upper bounds tends uniformly to infinity. This gives strict increase.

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

The asymptotic proof is a written mathematical result. A second research agent independently checked the operator order, conditional distributions, martingale estimate and final exponent. OptimistPrefix.lean proves the prefix property and the displacement bound for general nested supports in a seminormed additive group. OptimistInverse.lean checks the inverse-offset characterization, finite covering bound and final polynomial inequality. The pinned Lean 4.33.1 audit of the displacement theorem reports only propext, Classical.choice and Quot.sound. The probabilistic theorem and full row conjecture have separate formalization work outstanding.

Two independently generated small programs gave a practical check. Gaston's Qwen wrote the forward simulator on the first attempt. Beauty's Qwen wrote the transposition enumeration from its defining conditions on the first attempt. We used both implementations unchanged. The transposition count matched the formula for m=1,…,80 and independently matched direct forward enumeration of all permutations for m≤9. The resulting counts for m=4,…,9 are 4,12,32,60,108,168.

In a separate experiment, a prompted inverse candidate generator required full forward-history replay to reject inadmissible codes. The combined method recovered all 46,234 permutations through n=8 and rejected all 2,455 well-formed unattainable codes through n=5. With 1,200 independent codes per pair, the observed fractions of successful codes for k=2 were 612/1200 at n=16, 919/1200 at n=64 and 1046/1200 at n=256. These finite samples illustrate the theorem.
