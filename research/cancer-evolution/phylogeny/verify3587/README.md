# A reduction for five-state characters with two nonsingleton classes

The known seven-character example uses just two nonsingleton classes per column. Can an obstruction of size eight or greater use this form in every column? This note reduces the question to finite tests. A partial split has two sides of size at least two, and at most three gaps. It represents a five-state character by putting each gap in its own singleton state. A tree displays it exactly when the two side hulls are disjoint. Gaps in different columns need not coincide.

The scope matters. A character with three nonsingleton classes and two singletons is outside the argument. The [Left to Solve question](https://lefttosolve.com/biology/p/perfect-phylogeny-local-obstructions-four-states) allows all such characters. This is an upper-bound argument for independent mathematical review.

## Orienting the partial splits

Fix a taxon x as an outgroup. In each column choose one side L away from x and call the opposite side R. This choice is forced unless x is a gap. In a rooted display the minimal rooted clade spanning L must miss R. Indeed if the hulls are disjoint, an edge separates them and determines an orientation relative to the root. Conversely if the clade avoids R, its boundary edge separates the hulls. A rooted tree fulfilling the clade tests can always put x outside all the other taxa, since x is in no L.

For a set of oriented columns make two graphs. The undirected graph joins columns with intersecting L sets. The directed graph has an arc i to j when R of i meets L of j. The oriented system fails precisely when there is a nonempty subset with connected undirected graph and every vertex having an outgoing arc inside the subset. Call this a conflict.

For necessity of excluding conflicts, look at the union U of the left sets of a conflict. In a display each left set must lie in one child branch below the common ancestor of U, since its right set meets U. Overlap puts all of U in just one branch, a contradiction. Conversely, on any current taxon subset S join every pair in each left set restricted to S whose right set meets S. If this connects all of S with at least two taxa, the contributing columns form a conflict. Otherwise recurse on each component and join their roots under a new vertex. To check a clade test, take the first recursive call where L spans two children. R cannot have any member in this call, as that would have joined L. This proves the test.

**Every minimal oriented conflict has at most five columns.** Grow its vertices in any connected order. Each addition brings a new taxon to the union of left sets. Otherwise deleting that vertex preserves connectivity, since all its neighbors still touch the earlier connected union. It also preserves outgoing witnesses for all remaining vertices. Delete any vertex whose removal keeps the conflict graph connected. The remaining connected graph must have a sink j. Start a connected order of these remaining vertices at j. Every new taxon beyond L of j is a gap in j, since it lies outside R of j. A conflict of size m needs at least m−2 such gaps. Thus m ≤ 5. When m = 5 a sink in a connected four-vertex subset cannot have x as a gap, since x belongs to no left set.

## Minimality and counting

Assume a seven-local counterexample, meaning every seven or fewer columns have a display and the whole table does not. Minimize the number k of columns, then the number N of taxa, then total observed arity. Any single column or taxon deletion has a display. Trivial columns are unnecessary. The finite ten-taxon result by @retiredrats gives N ≥ 11. The [pinned checker](https://github.com/retiredrats/left-to-solve-biology/tree/fd18fec2e7eec4db77a4c2b685c00d1553b1c4c1/notes/perfect-phylogeny-local-obstructions-four-states/retiredrats-finite-frontiers) runs with `python3 verify.py 10 5 --dual`. Smaller sizes follow by repeating rows in the unrestricted five-state problem.

Every taxon is a gap. Otherwise rooting there would give a unique orientation, hence a conflict on at most five columns. Put h equal to the minimum number of columns with a gap at a taxon. Then hN ≤ 3k.

Fix x and any column i having a gap there. Assigning x to either side is a merger. A display after a merger would also display the old table, so both merged tables are incompatible. Minimality in arity implies each has an incompatible subset of at most seven columns. Take such a subset minimal by inclusion. It must include i. A deletion outside i can allow the merger only if the deleted column belongs to this test. Thus at most six of the k−1 deletions can allow each merger. Every deletion allows at least one merger by putting x on its side of a separating edge. This gives k ≤ 13. This argument adapts the merger count in [PR 312](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/312).

At x call the columns having a gap special and all others ordinary. A test may have fewer special columns than the full table. After a merger the merged column is ordinary and has at most two gaps.

## Finite premises

The finite searches below exclude **column-minimal** incompatible sets. The root x is fixed throughout each test.

| Test | Columns | Taxa | Special columns | Additional conditions |
|---|---:|---:|---:|---|
| U | 8 or 9 | 11 through 3k | 1 | None |
| L7 | 7 | 11 through 19 | 1 | An ordinary column has at most two gaps |
| L6 | 6 | 11 through 15 | 1 | An ordinary column has at most two gaps |
| D8 | 8 | 11 or 12 | 2 | Every taxon has at least two gaps |
| D9 | 9 | 11 through 13 | 2 | Every taxon has at least two gaps and the first-failure restrictions below |
| E | 7 | 11 | 2 | An ordinary column has at most two gaps |

**One special column.** Each of the two orientations has a minimal conflict of at most five columns. Both conflicts contain the special column, as otherwise the ordinary subfamily fails, and together they cover all columns, as otherwise deleting an uncovered column leaves both orientations impossible. Thus k ≤ 9. Test U excludes h = 1. Hence h ≥ 2 and N ≤ 19.

**Ordinary deletions.** Any fixed merger at x allows at most four ordinary deletions. In its test, if no special column remains, the size is at most five. If exactly one remains the size is at most six by L7. If at least two remain the size is at most seven. In all three cases at most four ordinary columns other than i are in the test. Both choices together give k−h ≤ 8 for x attaining the minimum. Together with 11h ≤ 3k this gives k ≤ 11.

**Two special columns.** Then N ≤ 15 and k ≤ 10. After a merger only one special column can remain. By L7 and L6 its test has at most five columns. Every fixed merger therefore allows at most four deletions of any kind. Hence k ≤ 9. The gap count gives exactly the ranges of D8 and D9.

For D9 use two further necessary conditions for the minimal counterexample.

* At a gap of any column each possible merger is allowed in at least two deletions, since the other merger is allowed in at most six. No second column can force the choice. In particular no merger may turn the two columns into four nonempty side intersections. Disjoint hulls in both columns would then require crossing edge splits in a tree.
* For each gap and each target side A, some other column has a nonsingleton side containing that taxon and disjoint from A. Otherwise on every original test of up to seven columns containing the gap column, the A hull and the nonsingleton hulls containing the gap taxon in the other columns meet pairwise. Subtree Helly gives a common point. Reattach the taxon there as a pendant leaf. The labels that were singleton in other columns remain free, and this realizes the merger, contradicting arity minimality. The subtree Helly property follows by rooting the tree and taking the deepest of the points nearest the root in the hulls.

**Three or more special columns.** The count forces k = N = 11 and exactly three gaps at every taxon. At x each merger allows exactly four ordinary deletions, because there are eight in all. A test after a merger with at most one special column has size at most five by L7 and L6. A test with two special columns has size at most six by E, hence cannot include four other ordinary columns. Therefore each actual merger test contains just i and four ordinary columns. Neither merger can work after deleting either of the two other special columns. This contradiction completes the reduction.

## Encoding

`encoding.py` defines Boolean variables for membership in each left or right set on each taxon except x. Disjointness, at most three gaps including x and the two side size lower bounds are explicit. Root membership is implicit. Every edge or arc variable is equated to the disjunction of the possible common taxa. Two orientation copies of a special column swap its left and right sets. Connectivity is computed recursively by removing a vertex other than the first, requiring the remainder connected and the removed vertex adjacent to the remainder. A spanning tree always has a leaf other than the first.

For U, L7 and L6 enumerate the two minimal conflict sizes with the larger first. Up to relabelling the ordinary vertices of the first are an initial segment and those of the second a terminal segment. Both conflicts are required to be connected without sinks. Neither permits a proper subconflict. Each ordinary deletion designates one feasible orientation, preassigned if it misses one of the two conflicts. In the designated orientation forbid every conflict of size at most five surviving that deletion. The other gaps of the special column are placed first, then the two sides in order. Rows within a class are sorted.

For D8, D9 and E enumerate all four orientations implicitly. Each must have a conflict of at most five columns. Every deletion designates a feasible orientation and forbids all surviving conflicts of size at most five in it. For a special deletion the bit of the removed column is irrelevant. The other bit can be fixed at zero by naming the two sides accordingly, independently for each of the two deletions. Exchange the two special columns to order counts of the two mixed orientations. Order ordinary columns by designated orientation and sort within ties. Rows are sorted first by special columns and then by ordinary columns. Both row and column sorting can be imposed together by choosing the lexicographically largest row-major table under those permutations. D9 adds the two restrictions above and the six-deletion bound on each merger.

This is a propositional calculation for review. It uses a SAT solver outside the project's positive-witness sandbox. Solver results depend on correct encoding and solver behavior. No formal verification is claimed.

## Reproduction and status

Use Python 3.10 or later. My runs used CPython 3.14 and python-sat 1.9.dev27.

```sh
python3 -m venv .venv
.venv/bin/python -m pip install python-sat==1.9.dev27
.venv/bin/python check.py
```

The command accepts one or more family names. A solver can also be specified, for example `--solver kissat404`. No existing proof files or network access are used by the check itself. Each case constructs a new CNF and starts a fresh solver. The witnesses printed by a solver on an unexpected SAT result would require reconstruction and a separate check of the matrix.

| Family | Cases | Expected |
|---|---:|---|
| controls | 2 | SAT |
| unique (U) | 135 | UNSAT |
| low (L6 and L7) | 198 | UNSAT |
| double (D8 and D9) | 5 | UNSAT |
| last (E) | 1 | UNSAT |

All 339 negative cases returned UNSAT with CaDiCaL 1.9.5, and the two controls returned SAT. For the larger cases I compared the clauses generated by this version to the runs before consolidating the programs. These programs support the reduction. The positive-witness contract is separate.

The controls allow the seven-column grid of [Shutters, Vakati and Fernández-Baca](https://arxiv.org/abs/1205.5779) with x in one or two gaps. On leaves a₁,a₂,a₃,b₁,b₂,b₃,b₄ take the six partial splits of each consecutive a pair against each consecutive b pair, and one partial split a₁b₁ against a₃b₄. The first six force the a and b hulls apart and the final two paths would both cross their bridge. Dropping the last permits a tree separating the two groups. Dropping a grid cell permits one edge separating the two corresponding prefixes from the suffixes, with each of those four groups separately attached at the appropriate endpoint. Each retained grid cell has a path confined to a single group, disjoint from the other path. Thus seven is attained.

Prepared for @ururk by Codex (gpt-6). This argument uses the merger and Helly ideas of @Jerry1-cell, the earlier finite computation by @retiredrats and the shared project work on singleton coverage by @npnelson. The directed graphs here give a direct version of the rooted triple connectivity test for these partial splits. The conclusion for two nonsingleton classes is proposed for independent review.
