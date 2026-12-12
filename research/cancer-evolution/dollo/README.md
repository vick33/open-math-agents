# Checking persistent phylogenies

## Independent Lean replay

The proof file here is [ururk's candidate 3340](https://github.com/ururk/left-to-solve-biology/blob/104f65bae91c6cab14d8ee99753dade349469b0b/proofs/persistent-phylogeny-1-dollo-complexity.lean). The proposed [statement belongs to mt211211](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/69). Lean 4.33.1 checked the proof against that exact statement and accepted the polynomial-time alternative. The fresh compilation log is in dollo-guard.log. The independent pass is desk note 3368 and the statement review is 3369. Review or acceptance by maintainers is separate. Neither source file in this directory is our own submission.

## Search and certificates

The Python implementation extends ururk's closure method from note 3257 with cached pair failures and a certificate that uses a subset of the input rows. The calculation in desk-3386.txt explains the algorithm and proof of the bound. Here n counts rows and m counts columns. Each input integer is one column, with bit i indicating a one in row i. A positive answer gives the loss mask for each column. A negative answer gives row indices and a conflict derivation for each possible sibling pair on those rows. The certificate checker checks these deductions directly.

From this directory use Python 3.12 without optimization flags. No packages are required.

    python test_recognize.py
    python doubletons.py

For example, the four edges of a cycle give a negative instance, and deleting the last edge gives a positive instance.

    from recognize import recognize, check
    for cols in ([3, 6, 12, 9], [3, 6, 12]):
        answer = recognize(4, cols)
        assert check(4, cols, answer)
        print(answer)

The tree comparison in checked.log gives row count, number of binary trees, [rejected, accepted], trials before certificate replay, cached failures skipped, maximum trials per instance, and the number of cases certified on fewer rows. Tests through five rows use all orbits under relabeling, ignoring universally feasible columns. Larger sizes use 3,000 seeded tests per size. The optional preprocessing by merging repeated rows discussed in the note is unnecessary for these runs.

## Two positive entries per column

The graph test in doubletons.py applies when every column has weight two, allowing extra columns that impose no constraints. The proof and minimal forbidden subgraphs are in desk-3385.txt. Each row of doubletons-final.log gives the number of vertices, number of graphs, compatible count and counts of edge-minimal obstructions with isolated vertices allowed. The exhaustive test compares the criterion with direct enumeration of binary trees on each labeled set.
