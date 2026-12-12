# A smaller finite check for four-state perfect phylogeny

This is an independent review of ururk's proposed proof in [desk notes 3202 and 3204](https://lefttosolve.com/api/desk/board?problem=perfect-phylogeny-local-obstructions-four-states&since=3201). It combines npnelson's singleton observation (note 2400), the merger and rank arguments of [Jerry1-cell, PR 312](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/312), and [retiredrats' finite solver](https://github.com/retiredrats/left-to-solve-biology/tree/fd18fec2e7eec4db77a4c2b685c00d1553b1c4c1/notes/perfect-phylogeny-local-obstructions-four-states/retiredrats-finite-frontiers). The new restriction on the twelve-taxon pivot reduces the number of cases there by about 94%. The argument concerns complete, unordered characters with at most four states. This is a mathematical review with finite computations. The site's certificate for a larger explicit obstruction is a different contract.

## What the computation needs to exclude

A character partitions the taxa by state. A display is a tree on which each character extends to all vertices with each state connected. We may attach pendant copies of taxa and resolve high degrees with repeated labels. On such a tree, a character is displayed exactly when the subtrees spanned by its separate states are disjoint. Grow disjoint subtrees into unlabeled vertices to extend the labeling. A family is column-minimal incompatible if it has no common display but becomes displayable upon deleting any column.

The following three exclusions suffice. A pivot is a distinguished character of the hypothetical obstruction.

| Taxa | Excluded column-minimal incompatible families | Shapes | Pivot orbits | Nontrivial cover checks |
|---:|---|---:|---:|---:|
| 9 | At least five columns, with a pivot of arity at most three | 6 | 2,773 | 2,558 |
| 10 | At least six columns, any pivot of minimum display count | 11 | 50,351 | 41,567 |
| 12 | At least six columns, with a four-state pivot having exactly two singleton states | 37 | 135,256 | 116,230 |

The first two results extend to smaller tables by duplicating a taxon. A duplicate leaf can be attached beside the original, and it can be deleted in the reverse direction. Thus the status of every projected family is preserved. The last result extends to eleven taxa by duplicating a row in **a nonsingleton pivot class**. This choice preserves both singleton states. No assumption of taxon minimality is made in any finite search.

## Why these cases suffice

**Singleton coverage.** Suppose a family is minimal under both row and column deletion, incompatible, and has more than four columns. Each essential column has at least two nonsingleton states, since a single nonsingleton state and any number of singleton leaves can be displayed on every tree. Fix a row x. On the other rows, for any set of columns, join rows agreeing in some chosen column on a state different from x's. For all columns together this graph is connected. Otherwise display each component with x and identify the copies of x. Non-x states stay within a single component and all x-states connect there.

Among subsets of columns choose a largest graph component C of size at least two that differs throughout from x in one included column v. Such a component exists by taking v alone. It consists of t ≤ 3 entire non-x classes of v. Take v and at most t−1 columns supplying a spanning tree between these classes. If C is proper, add a column supplying an edge from C to its exterior. In this smaller graph the enlarged component uses at most four columns, so they have a common display. The paths witnessing the graph edges have connected union and avoid x. Its nearest point to x lies on a path witnessing a non-x state in some chosen column. Every path from x to an enlarged-component leaf goes through this point. Connectedness prevents that column from returning to the state of x. This contradicts maximality. Thus C comprises every other row, giving a singleton at x.

Consequently any column-minimal obstruction on exactly five columns containing a column of arity at most three reduces by row deletion to at most 1 + 4·2 = 9 taxa. Row deletion preserves compatibility of all proper column subfamilies. The first finite check excludes it.

**Merger count.** Suppose every five columns or fewer admit a display but the whole family does not. Minimize the number k of columns, then N of rows, then total observed arity. We have k ≥ 6, N ≥ 11 by the second check, and singleton coverage. Merge a singleton in column i into any fixed other state there. Incompatibility persists since we could undo the merger by relabeling one pendant leaf. Arity minimality now forces an incompatible set of at most five columns. A minimal such set contains i, now of arity at most three, and therefore has size at most four by the preceding paragraph. At most three omissions outside i can permit this fixed merger, since each must hit that set.

In every display omitting one column other than i, the singleton can merge into some nonsingleton state in i. Follow a shortest path from its leaf to the nearest nonsingleton hull. No other singleton leaf is internal on the path. With t nonsingleton states we get k−1 ≤ 3t. Hence k ≤ 10. For k ≥ 8, each singleton-bearing column needs t ≥ 3 and can carry at most one singleton. Coverage forces N ≤ k ≤ 10. For k = 6, coverage gives N ≤ 12. The remaining case is k = 7.

**Seven columns.** For each pair of columns consider the bipartite graph on their observed states, with an edge for each observed pair. In any display, subdivide simultaneous changes into individual changes. A joint label has a connected fibre by intersection. Contracting all edges changing neither coordinate gives a tree of joint labels with (a−1)+(b−1) edges for arities a,b. Thus the completed bipartite incidence has a+b−1 edges and is connected, hence is a tree.

The observed pair components distinguish rows. Suppose x,y lie in the same component for every pair. Choose i isolating x. At least two coordinates differ, since otherwise x could be added next to y after deletion. For each two differing coordinates the two observed edges are disjoint. The first intermediate edge on their observed path separates them even in the completed tree. The walk of joint labels along the display path must visit it. The coordinate it shares with x cannot have changed earlier and returned. Hence the pair specifies a strict order of first changes. Triple compatibility excludes directed triangles, so this is a total order. Column i comes first since its x-state has degree one. Let j come second. At the first required intermediate edge (c,xⱼ), all other retained coordinates still equal those of x. Coordinates agreeing at x and y stay fixed, and j must change before any later differing coordinate. Attach x there with i-value c and remove the old leaf. The same c works in all five omissions outside i,j, contradicting the merger bound.

Work over the binary field with functions of the rows modulo constants. Let Vᵢ be functions of column i. For a compatible projection the sum of its column spaces has dimension equal to the number of distinct projected rows minus one. Indeed the preceding tuple classes have disjoint hulls by connected intersections. Their observed incidence with a newly added character is a forest. Peeling leaves expresses each joint edge indicator in terms of vertex indicators, proving the dimension assertion inductively.

The pair intersections are generated by indicators of observed incidence components. Choose a basis of their sum B from these indicators, assigning each to a generating pair. The resulting multigraph has b = dim B edges, degrees dᵢ and sᵢ = dim(Vᵢ ∩ B) ≥ dᵢ. Every proper vertex cover J distinguishes the rows by reading all basis values. Its projection is compatible, so quotienting by B gives N−1 ≤ b + Σ over J of (3−sᵢ). Give vertex i weight 3−sᵢ. Positive-weight vertices induce maximum degree two. On bipartite components omit the heavier color class. On odd cycles all weights are one, so omit a maximum independent set. There are at most two odd cycles. If all weights vanish omit any vertex. This gives a proper cover with 2(N−1) ≤ 2b + 21 − Σsᵢ + 2 ≤ 23, hence N ≤ 12.

**Pivot reduction.** In both remaining cases k = 6,7 and 11 ≤ N ≤ 12. Since N > k, singleton coverage forces a column with two singletons. Essentiality forces two further nonsingleton classes. This is exactly the restricted pivot in the last finite test. It excludes both cases, with no need to test the other twelve-taxon pivot types.

**Sharpness.** On six taxa take the four characters pairing consecutive a's and consecutive b's in all combinations, for a₁,a₂,a₃ and b₁,b₂,b₃. Add the character pairing a₁ with b₁ and a₃ with b₃. Leave unused leaves singleton. The first four separate the a and b hulls, forcing both last paths across their connecting edge. Deleting the last column permits those separated hulls. Deleting combination (i,j) permits a central edge with the two prefix subtrees through aᵢ and bⱼ attached to one endpoint and the two suffixes to the other. This is the [Shutters, Vakati and Fernández-Baca grid](https://arxiv.org/abs/1205.5779). Together the arguments support the proposed threshold five.

## Replay and audit

The original C++17 program, shape generator, audit helpers and reference counts come from [retiredrats' pinned commit](https://github.com/retiredrats/left-to-solve-biology/tree/fd18fec2e7eec4db77a4c2b685c00d1553b1c4c1/notes/perfect-phylogeny-local-obstructions-four-states/retiredrats-finite-frontiers). The pivot and covering approach credits [Wu and Peng](https://doi.org/10.5281/zenodo.24711094). The change in pivot.cpp is limited to the pivot filter and eligibility of the remaining columns. In particular a pivot chosen for its arity or singleton count **cannot** be assumed to have minimum display count. All base columns remain eligible in those two searches.

Choose a reference tree displaying every column except the pivot, which it must fail. For each binary tree displaying the pivot, consider the set of eligible reference columns it fails. An obstruction corresponds exactly to a minimal hitting set of these sets together with the pivot. Removing the pivot restores the reference tree. Removing another column must leave a row of the hitting problem uncovered. The dynamic program computes the inclusion-maximal sets of simultaneously displayable reference columns for each rooted cluster, retaining only splits permitted by the pivot. Removing a dominated mask is sound because all subsequent combinations take intersections. Complementing the final masks gives the minimal rows of the hitting problem. Both cover solvers require each selected column to retain a private row and agree on every decision.

To reproduce from the phylogeny directory on Linux, use Python 3.12 and a C++17 compiler. The local runs used Zig 0.14.1 as the C++ driver. The script processes four tree shapes concurrently by default. Each invocation of the solver handles one tree shape.

    python3 check_runs.py --shapes
    c++ -O3 -std=c++17 -DSECOND_COVER -DMASK_WORDS=20 pivot.cpp -o pivot
    python3 replay.py pivot 9 10 12 > pivot.log
    python3 audit_local.py > independent.log
    python3 check_runs.py --project

The independent counter builds the restricted partitions directly, comparing tuples of blocks under each shape's permutations. For the unrestricted ten-leaf count it uses the original Burnside check. Across 54 shapes the quartet procedure agreed with 6,912 sampled decisions. The files pivot.log, independent.log and summary.log contain the results. At six leaves the known five-column example has no display and its five single deletions have 1, 1, 1, 1 and 9 displays respectively.

For a separate replay of the unrestricted twelve-taxon premise used by ururk, run the original solver and compare every shape with the pinned counts.

    c++ -O3 -std=c++17 -DSECOND_COVER -DMASK_WORDS=19 verify.cpp -o original
    python3 replay.py original 12 > full12.log
    python3 check_runs.py --full --project

The reduced argument stands on the three tests in the table alone. It does not rely on the stronger unrestricted check.

The unrestricted replay returned no counterexample in 2,203,493 pivot orbits. Both cover solvers agreed on all 1,916,109 nontrivial decisions. Each shape matched the reference counts. The separate quartet check agreed on 4,736 projected decisions. See full12.log and summary12.log for this replay.
