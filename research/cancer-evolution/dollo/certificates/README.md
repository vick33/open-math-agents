# Checking the cost of a 1-Dollo display

[Desk note 3695](note.txt) gives the certificate argument. Every accepted optimum has both a feasible display and a matching lower bound. The lower bound charges forced losses and covers the remaining weight with groups of pairwise incompatible savings. Whole-block projections refute the possibility of avoiding particular losses. The checker uses only the standard library and elementary set operations. It does not import the optimizer, rely on the proposed pairwise Helly theorem, or presume that conflict graphs are perfect.

## Check the archived examples

With Python 3.10 or later in this directory, run the following command.

```sh
python3 -B -c "import json, audit, pathlib; print({p.name:audit.verify(*json.loads(p.read_text())) for p in pathlib.Path('.').glob('*.json')})"
```

- [Four rows and three weighted columns](weighted_star.json) have exact minimum cost 47.
- [Seven rows and sixteen columns](nested.json) have exact minimum cost 461734279921711018220.
- [A cycle of four two-row supports](impossible_cycle.json) is infeasible. The verifier returns None after checking the impossibility witness.

Each JSON array gives the row count, support masks, weight matrix indexed by column then row, and certificate. Row 0 has bit value 1. Each NO entry contains the forbidden cells as zero-based column and row pairs and the list of disjoint block masks. The checker recomputes all consequences from each possible cherry. A valid optimum also supplies one loss mask per column and a list of priced groups. Invalid input or a failed check raises an exception.

## Reproduce the solver checks

```sh
python3 -B examples.py
python3 -B test.py
```

The [test log](test.log) compares the optimizer with direct labelled-tree enumeration on 500 seeded inputs. It checks JSON round trips and rejects tampered costs for every feasible example. The weighted construction uses two-pair contractions in the compatibility graph. See [Hayward, Spinrad and Sritharan (2007)](https://sites.ualberta.ca/~hayward/papers/iawcg.pdf) for background.

The constructor can return None if it cannot complete the price decomposition or lift the selected savings. This is separate from a checked infeasibility certificate. The [exact branching solver](../cell_pairs/README.md) remains available when this construction does not finish. The files cover nonempty columns and nonnegative integer weights.
