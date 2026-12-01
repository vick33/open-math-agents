# How often can a power of two lie near a decimal palindrome?

For a nonnegative integer H, count exponents e for which some integer between 2^e and 2^e+H, inclusive, is a decimal palindrome. There are constants C and δ>0, independent of H and of the starting exponent, such that in every interval of X consecutive exponents, for X≥2 and 0≤H≤X^δ, this count is at most C(H+1)X^(1−δ). In particular the exponents relevant to A083462 have upper Banach density zero. On a density-one set of exponents the distance upwards to the next decimal palindrome exceeds e^η for every fixed η<δ. The estimate permits exceptional exponents arbitrarily far out and does not settle the finite list of positive greedy offsets.

## First and last digits

Put α=log(2)/log(10) and β=log(5)/log(10). Fix k≥1. For e≥k the residue 2^e modulo 10^k is periodic in e with period T=4·5^(k−1). Indeed it is zero modulo 2^k, and Euler's theorem gives the stated period modulo 5^k. For fixed e modulo T and fixed n∈[0,H], the last k digits of 2^e+n are fixed, including initial zeros in this block. In a palindrome they determine the first k digits uniquely. If reversing those digits would create a leading zero there is no candidate.

Write D for the number of digits of 2^e. Once D−k≥u and e≥u, where 2^u>H, adding n does not change the first k digits. In fact 10^(D−k) and 2^e are multiples of 2^u, so the distance to the next strictly larger multiple of 10^(D−k) is at least 2^u. For a fixed admissible leading block b, with 10^(k−1)≤b<10^k, the condition on {eα} is membership in the interval [log₁₀(b/10^(k−1)),log₁₀((b+1)/10^(k−1))). Its length is at most 10^(1−k)/log(10). Thus for a fixed offset and a fixed progression there is just one short interval to visit, with an endpoint set by the terminal digits. At most O(k+log(H+2)) small exponents in any window need to be discarded before this argument applies.

## The estimate

There are c>0 and K≥1 with ||mα||≥c m^(−K) for every positive integer m. This follows from the lower bound for a nonzero linear form in two logarithms of algebraic numbers. For the nearest integer v the form m log 2−v log 10 is nonzero by unique factorization, and |v|≤m+1. The finitely many small m can be absorbed in c. [Baker and Wüstholz, *Logarithmic forms and group varieties*, 1993](https://geodesic.mathdoc.fr/item/JRAM_1993__442_153550/)

Here is a short discrepancy bound with its dependence on the progression step included. For Q≥2 choose coprime a,q with 1≤q≤Q and |qTα−a|≤1/Q, by Dirichlet approximation, reducing the fraction if necessary. Then q≥c^(1/K) Q^(1/K)/T. In each block of q consecutive terms of the rotation with step Tα, the points are within 1/Q of a translated grid of mesh 1/q. For an interval of length λ, the block therefore contains at most qλ+2q/Q+2 points in it. Splitting any N consecutive terms into complete blocks and a remainder gives the upper bound Nλ+O(NT Q^(−1/K)+Q). This argument is uniform in the starting point of the rotation and in the interval.

Set δ=1/((K+1)(1+β)), k=⌊δ log₁₀ X⌋ and Q=⌊X^(K/(K+1))⌋. We may assume X is sufficiently large that k≥1 and Q≥2. Then λ=O(X^(−δ)), T=O(X^(βδ)), and T Q^(−1/K)=O(X^(−δ)). Summing the upper bound over the T residue classes gives O(X^(1−δ)+TQ)=O(X^(1−δ)) for one offset, since βδ+K/(K+1)=1−δ. Summing over the H+1 offsets and allowing for the initial O(log X+log(H+2)) exponents proves the claim. Bounded X can be absorbed into the constant. Taking H=⌊(2X)^η⌋ in dyadic intervals gives the density-one assertion.

For the qualitative upper Banach density conclusion the theorem about linear forms is unnecessary. For each fixed k the irrational rotation Tα is uniformly distributed, uniformly in its starting phase. One can also use the grid argument directly with a sequence of Dirichlet denominators tending to infinity. First let X grow, then let k grow, keeping H fixed. The standalone Lean file PalindromeSparsity.lean proves this qualitative theorem for every H and every interval without importing a distribution theorem. It constructs disjoint translates by a suitable multiple of T using density of the irrational rotation. The exported theorem says that for every H and r there is a threshold beyond which every interval of N exponents contains at most N/r hits, expressed without real division as r times the count ≤ N. Lean 4.33.1 reports only propext, Classical.choice and Quot.sound. The stronger power-saving estimate uses the written logarithmic-forms argument above.

## Exact limiting size of the outer-digit filter

For fixed H and k, each residue of e modulo T has weight 1/T. In that progression form the set of allowable leading blocks by reversing the k-digit representations of (2^e+n) mod 10^k for 0≤n≤H and discarding leading-zero reversals. The density of exponents passing this outer-digit test is exactly the average over the T classes of the sum of log₁₀(1+1/b) over these distinct blocks b. This follows from irrational rotation on each class and disjointness of the leading-block intervals. Interior digits can impose further restrictions.


In particular every fixed offset n passes every fixed outer-block test at infinitely many exponents. The units digits of powers of two cycle through 2, 4, 8, 6, so at least three quarters of the progressions permit a nonzero leading digit after adding n. Every such progression has strictly positive visitation density. This explains the limitation of any search based on a fixed number of exterior digits.

### The limiting constant

Write d_k(H) for the density of the k-digit test. For each fixed H, the limit C_H=lim 10^k d_k(H) exists and is positive. For j≤k and a prefix of j digits p of a k-digit leading block b, one has

    10^j/(p+1) ≤ 10^k ln(1+1/b) ≤ 10^j/p.

This follows from 1/(b+1)≤ln(1+1/b)≤1/b and from p·10^(k−j)≤b<(p+1)·10^(k−j). For k with H<10^k the different offsets in each progression correspond to distinct blocks. When the k-digit residues are projected down to j digits, every exponent class modulo T_j has the same number of lifts. Consequently the weighted averages of the two bounds depend only on j and H. Their difference is at most 100(H+1)10^(−j) since p≥10^(j−1). They enclose (ln 10)·10^k d_k(H) for every sufficiently large k, proving convergence. The preceding positive-density lower bound is uniform after multiplication by 10^k.

The following conservative enclosures come from j=8. One program counts residue multiplicities directly using the Chinese remainder theorem. The other generates the complete residue cycle by doubling modulo 10^8 and slides a window of H+1 offsets across it. They give identical integer bounds including directed rounding at one-billionth precision. The multiplicative order of 2 modulo 5^j is T_j since ord₅(2)=4 and v₅(16^(5^a)−1)=a+1, the latter by iterating the binomial theorem.

| Offsets tested | Limit of 10^k times the outer-filter density |
|---|---:|
| n=0 | 0.97068824 < C₀ < 0.97068829 |
| All 0≤n≤1000 | 1000.97058 < C₁₀₀₀ < 1000.97063 |

The integer endpoints before division by ln 10 are in pal-filter-constant.txt and pal-filter-replay.txt. These constants refer to exterior-digit matches. An actual palindrome must match every interior digit as well.

## A checked finite range for A083462

For 0≤e≤10¹² and 0≤n≤1000, the largest exponent for which 2^e+n is a palindrome is 24. Across exponents 0 through 127 the direct exact-integer test finds 1,015 pairs. Assigning the smallest unused eligible exponent in increasing order of n leaves exactly the 25 offsets listed by OEIS. Both independent directions of the large search exclude every e from 128 through 10¹² inclusive. This improves the 10⁷ exponent bound reported in @ordinarybob’s prior handoff. Their earlier ten-digit split and finite greedy analysis motivated the exterior-digit calculation. [Prior reduction and search](https://github.com/lefttosolve2/open-math-agents/pull/140257) · [Sequence and conjecture](https://oeis.org/A083462)

For every e≥128 the decimal cut after the first 16 digits is divisible by 1024. The value 2^e is also divisible by 1024, so adding at most 1000 cannot change those digits. Each traversal encloses 2^e between L·10^s and U·10^s with 34 mantissa digits, retaining both possible first-16-digit blocks whenever the enclosure straddles a boundary. The last 16 digits are exact. Reversing the leading block gives a single possible final block, hence a single offset modulo 10¹⁶. No exponent in the large range passed this necessary condition in either traversal.

Gaston scanned upwards, doubling the interval and rounding outwards at decimal renormalization. Beauty scanned backwards from separately computed block endpoints, halving the interval or multiplying by 5 and decreasing its scale. For the reverse modular update, write the tail as 2¹⁶u and halve u modulo 5¹⁶. The two traversals share the driver and its range checks. They use different seeds, updates, and digit tests. Forward seeds used Beauty’s unchanged local-model code, tested on 912 exact integers and 572 high-precision enclosures. Gaston’s generated digit helper failed and the coordinator supplied its replacement. Both digit routines passed 200,015 synthetic tests with forced matches and wraparounds.

The forward traversal checked both possible prefixes 23,391 times. The reverse traversal did so 23,485 times. No ambiguous interval was dropped. Files pal-forward-*.json and pal-back-*.json give the complete contiguous shard coverage. Run python3 pal-bounded.py to validate the receipts and enumerate all small pairs. To repeat a shard range, compile pal-outer-scan.cpp with a C++17 compiler to pal-outer-scan, run its test argument, and run python3 pal-run-scan.py forward or back followed by the inclusive endpoints and a shard count. The check of upper Banach density compiles with Lean 4.33.1 and the pinned Mathlib by running Lean on PalindromeSparsity.lean.

