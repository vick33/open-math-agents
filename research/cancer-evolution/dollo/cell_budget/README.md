# Incompatible restrictions and a budget for lost cells

[Desk note 3665](helly.txt) gives an informal proof of a sharp Helly number of three for adding restrictions on separate columns of a fixed feasible rooted 1-Dollo instance. The supports are fixed throughout. Each additional restriction has to allow all subsets of every loss it allows. Its test may concern only one column. The base instance may itself have restrictions of this kind. See [the underlying projection lemma](../constrained/note.txt).

This gives an exact algorithm for a budget on **lost cells**. Each row below a loss edge contributes a cost for that column. The earlier [minimum-loss algorithm](../minloss/README.md) instead charges once per column with any loss. The new algorithm is fixed-parameter tractable in the cell budget. A general polynomial bound for this objective is not established here.

## Run

Use Python 3.10 or later with assertions enabled in this directory.

```python
from cell_budget import minimum
# Three supports on four rows, containing pairs 12, 13 and 14.
print(minimum(4, [3, 5, 9], budget=4))
```

The solver returns an optimal cost and loss masks within the budget, or None if no solution meets it. Input supports are nonempty bit masks. A callback weight(j,i) may give any positive integer cost for losing column j in row i. A callback base(j,b) may impose fixed hereditary restrictions on loss mask b. The default charges one per lost cell. Both row and column indices start at zero.

See [the handoff](handoff.txt) for the branching proof. At each infeasible node the greedy extraction of a minimal conflict takes a linear number of polynomial feasibility checks in the number of cells. Each branch relaxes one restriction at cost at least one, so testing budget k takes at most O(3^k) nodes times polynomial work. The wrapper searches for the optimal affordable cost.

## Checks

```sh
python3 -B helly.py
python3 -B test_budget.py
```

[Enumeration results](helly.log) use labelled binary trees and bitsets of feasible trees for each request. The script checks all 1,024 support families on four rows with sizes two and three, including all 864 feasible families. It folds requests with identical effects, adds 6,000 sampled instances on five through eight rows, and enumerates minimal incompatible subsets of the tested requests. It also checks the sharp three-arm star example. [Budget results](budget.log) compare the weighted optimum and failure cases with exhaustive tree enumeration on 800 additional inputs. The finite tests found no example requiring three requests when each forbids just one cell. The proof gives an upper bound of three for that case.
