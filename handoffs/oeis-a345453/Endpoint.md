# Exact support and the final two comparisons for optimist sorting

Viktor Vincze (@vick33) with Codex, 30 November 2026.

For every n≥3 the possible sorting times are exactly the integers from 0 to n−2. For every n≥5 the last three entries obey

    T(n,n−3) > T(n,n−2) > T(n,n−1) = 0.

More precisely T(n,n−3)≥T(n,n−2)+T(n−1,n−3). All three results are proved in OptimistMaximal.lean against the exact project step and count. The OEIS entry already states that the final column vanishes. @jh005479-sudo proved strict decrease of active support at each nontrivial step and the uniqueness of recovery from an active set, pivot and successor. We use both results. The four-insertion construction proves attainability of the upper bound at every size. [Sequence](https://oeis.org/A345453) · [Earlier formal results](https://github.com/lefttosolve2/open-math-agents/pull/161775)

## Support bound and explicit witnesses

A permutation moving at most three points sorts in at most one step. On two active positions the only derangement swaps the two letters. On three positions the only derangements are the two cyclic shifts. Every nontrivial step fixes at least one new position. By induction, a sorting time k≥2 requires at least k+2 moved positions.

For a permutation q on 0,…,m−1 and a pivot a in {1,…,m}, insert a fixed position and letter at a, lifting every original index and value u to u+[u≥a]. Call the resulting permutation s. Form p as the cyclic left shift p(i)=s(i+a mod (m+1)). If p is a derangement, its first letter is a, so the first forward optimist move recovers s exactly. Inserting a fixed point commutes with every forward move because the remaining active positions keep their relative order. This construction therefore increases both size and sorting time by one. The Lean proof verifies both cancellation and commutation.

Start at the size-ten permutation

    (5,7,4,2,0,9,3,6,1,8).

It sorts in eight steps. At base size m=10+4t apply the next four pivots in order

    2, m−1, m+1, 3.

The four source sizes are m,m+1,m+2,m+3, respectively. All four outputs are derangements forever. The coordinate argument below gives a finite verification for every t. Smaller maximal witnesses are checked directly. To realize a shorter time k on n points, append fixed points to a maximal witness of size k+2.

## Why the four pivots work

Under an insertion with pivot a a previous graph point (i,v) moves to position i+m+1−a if i<a and i+1−a otherwise. Its value becomes v+[v≥a]. A new graph point appears at (0,a). These formulae use the current size m. After the four specified insertions an old position i becomes

    i+1 for i=0,1;    i+2 for 2≤i≤m−2;    i+3 for i=m−1.

An old value v becomes

    v for v=0,1;    v+2 for 2≤v≤m−3;    v+3 for v=m−2;    v+4 for v=m−1.

At the end of the block, of size u=m+4, the four newly created points are (0,3), (3,2), (u−3,u−2) and (u−1,u−4). Each point of every subsequent block is consequently either one of ten seed points followed through t blocks, or one of four new-point types followed through t blocks.

Their coordinates have simple closed forms. If the starting position was interior, it increases by 2t. An old top position gains one additional unit after the first block. The initial positions 0 and 1 satisfy the same linear rule after at most two startup steps. Values 0 and 1 remain constant, the top value increases by 4t, and the next-to-top value has one extra unit after its first block. All other values increase by 2t. Checking these fourteen families at the four phases of a block requires only linear inequalities. In the Lean file, the declarations iterate_block, seed_safe, born_safe and phases verify these cases. The final theorem row_support constructs the witnesses for the actual project sorting process.

## The strict tail

At n=k+3 with k≥2, any permutation of duration k+1 moves all n points. Its successor has duration k and moves all but one point, because it loses at least one moved point and still needs at least k+2 of them. The unique newly fixed point is the old first letter, so knowing the successor recovers the pivot, the full active set and the predecessor. Thus forward sorting injects the duration-(k+1) level into the duration-k level. Its image moves position 0, since its unique fixed point is the nonzero pivot.

A second, disjoint injection into the same duration-k level inserts a fixed zero into any duration-k permutation on n−1 points. Every member of this image fixes zero. Adding their cardinalities proves the stated quantitative gap. The size-(n−1) extremal construction makes that gap positive.

## Search and reproducibility

An exact six-shard tree search, partitioned by the six maximal derangements at size four, gives the following T(n,n−2) for n=14,…,19.

| n | 14 | 15 | 16 | 17 | 18 | 19 |
|---|---:|---:|---:|---:|---:|---:|
| Count | 6,834 | 27,004 | 116,998 | 545,802 | 2,739,318 | 14,643,818 |

Beauty's coding model supplied the independent forward/deletion oracle on its first attempt. Gaston's model supplied the inverse extension generator after one diagnostic correction to its handling of values. The unedited retry matched the independent oracle on all 17,008 derangements of sizes two through eight and all 48,690 singleton edges from their next sizes. The exact counts through size fourteen also matched a separate Python tree. The periodic pivot search ran on both servers; Beauty's CPU shard found the displayed seed and rule. The subsequent proofs use the Lean kernel. The input hypothesis of row unimodality is never used.

Build OptimistMaximal.lean in the pinned project environment with the statement module OMAStatements.S_oeis_a345453 available. The final declarations are OptimistSharp.row_support, OptimistTail.gap and OptimistTail.strict_tail. The axiom audit reports only propext, Classical.choice and Quot.sound. Row unimodality in the interior is open.
