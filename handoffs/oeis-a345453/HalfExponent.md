# A lower bound of one half for the logarithmic exponent

Let E(n)=T(n,n−2) for optimist sorting. For all sufficiently large n,

    E(n) ≥ floor(n/log n)^floor(n/2 − n/log n).

Here log is the natural logarithm. Consequently liminf log E(n)/(n log n)≥1/2. This strengthens the kernel-checked bound with exponent floor(n/1000). The argument below exploits the monotonicity of the two displacement errors and limits how many graph points can block two different pivots. [Earlier counting theorem](Abundance.md)

## A small interval for the original points

Use the maximal witness at any base size m=10+4t. Remove the ten original seed points from consideration. Every other graph point (i,q(i)) of the base permutation satisfies |q(i)−i|≤5, as follows from the four possible birth types. After r arbitrary permissible insertions let N=m+r. Relative to the image b of the original position 0, the clockwise distance of the image of i is i+e_i. The ordinary zero-based coordinate of the image of the original value v is v+f_v. Both e and f are nondecreasing integer sequences with all entries between 0 and r. In circular order, e counts the new positions passed on the arc from the origin. In linear order, f counts the new values below a given old value.

The differences e_i−f_i lie in an interval of width at most r. Indeed, for i<j their difference is (e_j−e_i)−(f_j−f_i), and both increases are in [0,r]. Next, summing over the base points with |q(i)−i|≤5 gives

    Σ_i |f_q(i)−f_i| ≤ 10r.

Each jump f_{h+1}−f_h can contribute only from indices i in [h−4,h+5]. This gives at most ten occurrences. The sum of the jumps is at most r. For an integer s≥1, delete at most 10r/s further points so that every retained i satisfies |f_q(i)−f_i|≤s.

In ordinary signed coordinates the displacement of each retained point is z or z−N, where

    z=b+(i−q(i))+(e_i−f_i)+(f_i−f_q(i)).

All its possible z lie in a single integer interval of width at most r+2s+10. At the next insertion a fixed point requires the candidate pivot to equal its old signed displacement plus some δ in {−1,0,1}, taken modulo N+1. In that modulus z−N equals z+1. All retained points together therefore forbid at most r+2s+14 candidates: reducing a consecutive interval modulo N+1 never increases its cardinality. The remaining graph has at most r+10+10r/s exceptional points.

## Most points block at most one pivot

Place a current graph point at (j,v). It forbids a pivot 1≤a≤N exactly when

    a ≡ j−v + [j≥a]−[v≥a]  (mod N+1).

If j>v and d=j−v, the only possibilities are a=d and a=d+1. The first is valid outside (v,j], the second inside. Both can occur only when d=v. If j<v, the only candidates are d+N+1 and d+N. They can both occur only when d+N+1=v+1. In both cases j≡2v (mod N). The case j=v cannot occur in a derangement and would block no positive pivot. Call points satisfying j≡2v the doubling points. The exceptional set therefore forbids at most its size plus the number of doubling points in the current permutation.

It is inexpensive to keep that extra count small. The new coordinates of an old point are j'≡j+[j≥a]−a (mod N+1) and v'=v+[v≥a]. Thus j'≡2v' implies

    a ≡ j−2v + [j≥a]−2[v≥a]  (mod N+1).

The correction on the right takes only four values, so each old point contributes to the doubling count for at most four candidate pivots. The newly inserted point (0,a) contributes for at most one positive pivot since 2a≡0 (mod N+1). The sum of all the resulting doubling counts over all N positive pivots is at most 4N+1. We can discard at most (4N+1)/s choices and ensure that the next count is at most s. This uses all candidate pivots in the upper bound, so it remains valid when we also require legality.

At the base stage, each of the nonseed doubling points has v≡i−v (mod m) and |i−v|≤5. The values in a permutation are distinct, giving at most eleven such points. Including the ten seed points bounds the initial doubling count by 21.

## Multiplying legal branches

Set s=ceil(sqrt(n)) for the final target size n. For sufficiently large n the base doubling count is at most s. Maintain that property at each step. The preceding bounds leave at least

    N − (r+2s+14) − (r+10+10r/s+s) − (4N+1)/s
      ≥ m−r−18s−24

pivots that preserve it and create a valid new extremal permutation. We used r≤N≤n≤s². This bound holds uniformly on the retained tree of extensions.

Choose m congruent to 2 modulo 4 so that R=n−m lies between floor(n/2−n/log n) and that integer plus three. Then m≥10 for large n, and every stage r<R has at least n−2R−18s−24≥floor(n/log n) available pivots. Each choice increases duration by one, and the forward map recovers the entire pivot history uniquely. Counting these paths proves the stated inequality. Taking logarithms proves the lower limit.

A second researcher independently checked the interval wrapping, jump count, two-pivot obstruction, averaging over doubling points and final limiting exponent. This stronger bound is a written theorem. The source of the earlier explicit bound checks the distortion and counting argument with Lean.

## Comparison with early columns

Fix 0<ε<1/2. For all sufficiently large n, the extremal entry E(n) exceeds every entry T(n,k) with 0≤k≤n^(1/2−ε). Indeed the fixation-time injection gives T(n,k)≤(n)ₖ(k+1)^(n−k). Uniformly over these k, the logarithm of this upper bound is at most k log n + n log(k+1) ≤ (1/2−ε+o(1))n log n. The lower limit proved above gives log E(n) ≥ (1/2−ε/2)n log n eventually. Thus any superlevel set strictly above the extremal entry is confined to columns beyond this range. [Fixation-time injection by @jh005479-sudo](https://github.com/lefttosolve2/open-math-agents/pull/161775)

OptimistHalf.lean checks the single-point pivot bounds, the oscillation of the displacement errors and the aggregate bound on large local jumps. The complete exponent-one-half argument is given above. Two independently generated programs tested the pivot calculations. The C++ routine matched direct construction on all 362,879 permutation and pivot pairs through size eight. The Python oracle classified all 173,880 graph points through size eighty, including 3,160 that forbid two pivots. The JSONL files contain fixed-seed path measurements and use the square root of the current size as the experimental cutoff.
