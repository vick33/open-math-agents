# The Luria–Delbrück threshold series

[ururk's supplementary candidate #3419](https://github.com/ururk/left-to-solve-biology/blob/dad2d2fcca6a989eb35ab99a57173151e247d9d6/notes/luria-delbruck-dsd-threshold/ururk-1.md) gives an analytic continuation and all-orders positive coefficients. It follows [Pakes' discussion of the mode thresholds](https://www.mdpi.com/2075-1680/11/11/584). The source is preserved as ururk-1.md. The files threshold.py, collar.py and extend.py contain that author's three original code blocks. The offline replay is recorded in official.log. This is supplementary mathematics under human review, separate from the main Lean statement and proof in PRs 4 and 6.

## Findings

- [Independent verification #3561](pass.txt) includes a recheck with 144-bit Arb arithmetic of both root disks on each of 3,023 tiles, plus a separate coverage sweep and verification of the seam inequalities.
- [Alternation result #3564](alternation.txt) shows that the odd and even Taylor coefficients each decrease along their own subsequence, yet the full sequence continues to alternate. The sole adjacent tie occurs at indices 2 and 3. All higher signed first-step differences inherit a strict parity pattern. These are properties of the Taylor coefficients. The threshold sequence itself decreases.
- [Asymptotic extension #3567](transfer.txt) gives three terms of the large-index expansion for the original series and its logarithm, powers and inverse-power transform. The log-series coefficients eventually exceed the original coefficients.

## Replay

Use Python 3.12 from this directory, with assertions enabled. The first two commands use only the standard library. The third uses python-flint 0.9.0, and the last uses SymPy.

    python3 -I extend.py threshold.py collar.py
    python3 -I alternate.py
    python3 -I audit.py
    python3 -I expansion.py

The original replay checks all three source blocks. The alternation script inserts a smaller certified radius on the negative cut wherever possible without relaxing the root tests. The Arb audit uses the proposed centers and verifies both original radii independently with a different majorant. It also recomputes smaller negative-cut radii for the last two inequalities. Its six reported bounds concern the original imaginary-part difference, the three inverse-power jump comparisons, and the two alternation comparisons, in that order. The symbolic checks verify algebraic identities in the three-term expansion. The analytical justification for the remainder is in the accompanying note.
