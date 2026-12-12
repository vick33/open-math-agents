# Pairwise conflicts for individual loss prohibitions

[Desk note 3684](pair.txt) proposes a sharper bound than the [general hereditary constraint result](../cell_budget/helly.txt) for requests that forbid a single zero cell from belonging to the loss of its column. The supports are fixed, nonempty and feasible. Every minimal impossible collection has at most two requests. On three rows with supports 12 and 13, each zero can individually avoid a loss, but both prohibitions together would force crossing clades. This shows sharpness.

The proof is informal and awaits independent review. It builds on the [constrained projection proof](../constrained/note.txt). Here a rootless support in the last part means an ordinary support containing none of the three distinguished rows. Prefixes and suffixes use the order from the top of a caterpillar toward its bottom cherry. For example, a support containing just one of the cherry leaves and at least one other row must lose exactly the other cherry leaf. Its gain is a suffix ending in the cherry. This explains the suffix rule used in the proof.

## Weighted cell losses

The [handoff](handoff.txt) describes the exact reduction to weighted vertex cover. Each zero entry is individually tested as forbidden. If that is impossible, it is charged as forced. A vertex for each remaining cell represents the request to avoid losing it. Edges encode incompatible pairs. The complement of a cover is jointly realizable by the proposed result. A feasible display loses at least the forced cost plus minimum cover cost since every edge requires some loss. Conversely a minimum cover and a display avoiding its complement attain this lower bound, including when some costs are zero.

The graph takes polynomial time to construct and can be reused with new weights. The exact cover solver in weighted.py branches on a vertex versus all its neighbors, separates components and memoizes subproblems. Its worst-case runtime can be exponential. With positive integer costs a separate budget test can branch on either endpoint of an uncovered edge, charging at least one unit per step.

```python
from weighted import build, optimize
columns = [3, 5, 9]   # 12, 13 and 14
graph = build(4, columns)
print(optimize(4, columns, graph))  # (4, [8, 10, 2])
```

Rows are bits starting at zero. The output contains the optimum and one loss mask per column. Pass a fourth argument weight(j,i) to optimize for the nonnegative integer cost of losing row i in column j. An infeasible family returns None.

## Reproduction

Run in this directory with Python 3.10 or later, assertions enabled, no third-party packages.

```sh
python3 -B test_pairs.py
python3 -B test_weighted.py
```

[Pair test results](test_pairs.log) use bitsets of all rooted binary trees. They check a common witness for every maximal pairwise-compatible set, independently of clade closure. There were 794 such sets in 440 feasible five-row orbits and 21,820 in 7,500 larger samples. All co-singleton supports are included because they are always displayable without requests, and omitting them corresponds to omitting their requests. [Weighted test results](weighted.log) compare the implemented reduction with labelled tree enumeration on 500 cases. For the 496 feasible cases all three scenarios matched, including zero weights and large integer costs. These finite tests supplement the argument.
