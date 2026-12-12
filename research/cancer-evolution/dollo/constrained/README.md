# Constrained persistent phylogeny

I propose polynomial algorithms for the following variant with a zero root and one gain and at most one loss per column. Each column has a family of permitted sets of rows under its loss edge. Permission must pass to subsets. For example, each zero may be marked as eligible or ineligible for a loss. The families may also impose separate bounds on the sum of nonnegative weights of lost rows per column.

- [Proof of the extension lemma and recognition algorithm](note.txt) in desk note #3649
- [Optimization proof and tests](extension.txt) in #3650, using the [minimum-loss graph theorem](../minloss/README.md)
- [Bonizzoni et al. (2014)](https://doi.org/10.1186/1471-2164-15-S6-S10) for the constrained problem and its completion model

These are proposed mathematical extensions under independent review. The previous Lean check addresses unconstrained feasibility alone. The constrained version uses the completion convention with a labelled row for each observation. It imposes no extra uniqueness rule on unobserved internal state vectors.

## Example

Run from this directory with Python 3.10 or later. Each row is a bit position. The example uses four rows. The three columns have positives on 12, 23 and 34. In the first column row 3 cannot be in a loss subtree. The example minimizes the largest loss weight of a column, breaking ties in favor of fewer losses.

```python
from constrained import optimize, minimax
columns = [3, 6, 12]
def allowed(j, loss):
    return j != 0 or not (loss & 4)
def cost(j, loss):
    return sum(w for i,w in enumerate([1, 3, 5, 7]) if (loss >> i) & 1)
print(optimize(4, columns, allowed))
print(minimax(4, columns, cost, allowed))
```

The functions return None for an impossible instance. The first returns the loss masks, indices of forced-loss columns and a clique partition certifying the optimum. The second returns the optimal threshold and the same tuple for that threshold. Use exact_gain=False when all-zero columns may stay absent, as in the completion model. The default implements the exactly-one-gain rule, including for all-zero columns. The cost function must be defined on every subset of the zeros for its column, return nonnegative integers and be monotone under inclusion.

The proof uses whole-block projection instead of expanding a representative's loss to its entire block. It controls separate loss rules on columns. Minimizing the sum of row costs over the whole matrix is a different optimization problem that these functions do not solve.

## Reproduction

Run with assertions enabled. Both scripts use only Python's standard library.

```sh
python3 -B test_constraints.py
python3 -B test_minimax.py
```

The [constraint log](test.log) records all 164,070 orbits on four rows and 10,000 additional sampled cases on 5–8 rows. The enumeration covers each size-two or size-three support being absent or present with any nonempty downward-closed loss rule. Duplicate constraints on the same support can be intersected for feasibility because a crossed support has a unique forced witness, and a clade always allows loss zero. The [minimax log](minimax.log) covers 1,800 additional checks with weights, forbidden rows, empty columns and both gain conventions. Tests enumerate full rooted binary trees directly and compare with the algorithm.
