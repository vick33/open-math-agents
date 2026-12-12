# Minimum total losses under the 1-Dollo constraint

I propose a polynomial-time algorithm for choosing a display with the fewest loss events. It uses the weak chordality of the incompatibility graph for zero-loss requests. The two parts of the proof are [desk note 3636](first.txt) and [desk note 3638](second.txt). These notes extend the feasibility argument of @ururk. The optimization proof is informal and awaits independent review. The previously checked Lean proof covers feasibility alone.

## Reproduce the results

Use Python 3.10 or later in this folder with assertions enabled. Both scripts use only the standard library.

```sh
python3 test_minloss.py
python3 stress.py
```

[Enumeration results](test.log) cover 19,702 cases. The small cases include all 10,688 orbits of support families on five rows restricted to support sizes two and three. The larger cases include samples with repeated, empty and near-full columns. For each of the 6,605 feasible inputs, the test compares eligible vertices, all 113,862 eligible pairs across the cases, and minimum loss totals with exhaustive enumeration of rooted labelled full binary trees. In 3,277 of those pair checks the two supports were laminar but still could not both be lossless. The [stress test](stress.log) checks matching upper and lower bounds on 1,200 additional feasible examples of 9 to 30 rows, using the closure algorithm for the lower bound.

## Use the solver

The rows are bit positions. The three columns in this example have ones on row pairs 12, 23 and 34.

```python
from minloss import solve, audit
columns = [0b0011, 0b0110, 0b1100]
result = solve(4, columns)
audit(4, columns, result)
losses, forced, blocks = result
print(sum(bool(t) for t in losses))  # 2
```

The solver returns None on infeasible inputs. Otherwise each entry in losses is the row mask of one loss clade, with zero meaning no loss. Taking the union with its support gives the gain clade. Column indices in forced and blocks are zero-based. Each forced index has an impossible lossless request. Each block contains mutually incompatible lossless requests, so it contributes at most one lossless column. The verifier checks the constructed clades and the matching lower bound directly.

The implementation minimizes the unweighted total. It handles repeated columns separately. For nonnegative rational costs the same reduction uses maximum-weight independent set on the graph. That weighted solver is outside this implementation.

## Graph algorithm

The code contracts two-pairs on the complement, retaining the original vertices in each contracted block. For a nonadjacent pair, removing its common neighbors separates the pair precisely when there is no induced path of length at least three between them. The disconnected case is allowed. A two-pair contraction preserves weak chordality. A clique using a contracted vertex lifts by choosing one endpoint adjacent to the remainder. Otherwise two members of the remaining clique see opposite endpoints exclusively, producing a forbidden induced path of length three. At completion the contracted blocks give a clique cover of the conflict graph and the lifted clique in the complement gives a matching independent set. See [Hayward, Spinrad and Sritharan (2007)](https://sites.ualberta.ca/~hayward/papers/iawcg.pdf). This implementation uses a simple polynomial scan for each pair.

A proof detail in part 2 is important. When taking the local crossing component at node A, use only actual input supports contained in A and made up of complete children. A support that crosses an old clade already has its witness there. Its restriction need not lift to the original support. Restricting an existing display verifies local feasibility. Conversely any local solution on whole children lifts at A, with the old witnesses kept and other nodes handled by an existing display.

