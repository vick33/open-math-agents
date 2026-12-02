# Terminal counts for the shuffle-square upper bound

The terminal correction depends on a residual length r and the difference d between the two track lengths. For fixed r, d and terminal word, group the distinct accepted pairs (q,s) by their first component q and sum the squares of the group sizes. The maximum over the listed differences for each residual prefix of the 0011-periodic word is:

| r | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Maximum | 1 | 1 | 1 | 2 | 5 | 10 | 20 | 45 | 97 | 232 | 481 | 1,037 | 2,336 | 5,330 |

The archive includes 105 parameter cells, the definitions of terminal pairs and mass, and proofs for both directions of the indexed transition. The kernel checks the input transitions and state deduplication. The CPU implementation prints the value in each cell. The full proof that the catalogue prefix fails to maximize for every half-length at least 119 uses these bounds, 140 period pages and 39 comparison pages. [Terminal sources](ResidualMassTables.tar.xz) · [Per-cell values](terminal-mass.log) · [Full Lean proof and audit](https://github.com/vick33/open-math-agents/tree/cefd171da3c72a4896d8ea1b42491f91240bfeff/scratch/oeis-a384728/quantitative119)
