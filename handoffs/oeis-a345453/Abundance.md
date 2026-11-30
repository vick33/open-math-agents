# How many permutations attain the worst-case sorting time?

For the optimist sorting distribution, write E(n)=T(n,n−2). For all sufficiently large n,

    E(n) ≥ (n/2)^floor(n/1000).

In particular log E(n)=Θ(n log n). Lean verifies the explicit inequality for every n≥10,000, using natural-number quotients on the left. The declaration OptimistAbundance.abundant_extrema in OptimistMany.lean uses the project's exact count. Its axiom audit reports only propext, Classical.choice and Quot.sound. The proof uses the extremal construction and the fact that a legal singleton predecessor can be recovered uniquely. [Construction and exact support](Endpoint.md)

## A maximal permutation with few displacement values

Choose m=10+4t. Consider the maximal-duration permutation obtained after t complete blocks from the size-ten seed. The number of distinct ordinary signed differences i−q(i) is at most 18, uniformly in m. The ten initial graph points contribute at most ten differences. Any point born in a subsequent block belongs to one of four types. Given its birth size u and the number of elapsed full blocks, the coordinate formulae in the preceding handoff give the table.

| Point at birth | Possible position minus value after any number of full blocks |
|---|---|
| (0,3) | −3, −4, −5 |
| (3,2) | 1 |
| (u−3,u−2) | −1, −2 |
| (u−1,u−4) | 3, 4 |

For example, the first point has position 0 at birth, 1 after the first block and 2t−2 after t≥2 blocks. Its value is 3+2t. This proves the claimed finite bound for all sizes in the progression.

## Distortion after arbitrary singleton insertions

Starting with this permutation q, perform r admissible singleton extensions with arbitrary chosen pivots. Write N=m+r for the resulting size. Each extension inserts a letter into the ordinary sorted order of values and inserts a position into the circular order of positions, then rotates the circle. Consequently the original m positions still occur in the same cyclic order, and the original m values still occur in the same linear order.

Let b be the present position of the original position 0. For every original index i, the clockwise distance from b to its image equals i+e_i for some 0≤e_i≤r. The integer e_i counts inserted positions on that arc. The present value of the original value v is v+f_v for some 0≤f_v≤r. Therefore the position minus the value of every original graph point at the current stage is congruent modulo N to

    b + i−q(i) + e_i−f_q(i).

The number of possible displacement residues for the old points is at most 18(2r+1). The r additional points account for at most r more. Write H=18(2r+1)+r.

## Counting the next legal pivots

For each candidate pivot a=1,…,N, insert the fixed point a and rotate left by a. The newly inserted point lands at position 0 with value a, so it causes no fixed point. An existing graph point (j,w) creates a fixed point precisely if

    a ≡ j−w + [j≥a]−[w≥a]  (mod N+1).

There are at most two signed representatives of any old residue j−w modulo N in the interval [−N+1,N−1]. Each gives at most three candidate residues for a modulo N+1. Thus at most 6H=222r+108 of the N pivots can fail. The estimate holds after *every* permitted choice of the preceding r pivots.

## Branching

For a target n, let m be the largest integer congruent to 2 modulo 4 with m≤n−floor(n/1000). For sufficiently large n, m≥10. The number of required extensions is R=n−m, between floor(n/1000) and floor(n/1000)+3. At each step r<R the lower bound on the number of valid choices is

    m+r −222r−108 ≥ n−223R−108 ≥ n/2

for all sufficiently large n. Each extension raises both size and duration by one, so every path ends at duration n−2. Distinct paths give distinct permutations. From the last permutation one recovers its pivot as the first letter, reverses the cyclic shift, deletes that fixed pivot, then repeats the procedure. Multiplication of the lower bounds gives the theorem. The trivial upper bound n! gives the matching order of logarithmic growth.

A second researcher independently checked the treatment of the changing modulus, the two signed representatives, the size progression and recovery of the sequence of pivots. The linear-time pivot generator was checked independently on all 17,008 derangements through size eight. The two servers found E(20)=83,398,188 and E(21)=502,522,674. Their six shards exactly reproduced the previous computation at every size from four through nineteen. In 2,560 further sampled insertions, a separate circular-order verifier checked the original positions and values, the distortion bounds and the displacement cover.
