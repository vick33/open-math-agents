# A384728 loses at every root length at least 119

For every integer n≥119, some binary word on 2n letters has more distinct shuffle-square roots than the length-2n prefix of 00110011…. The precise Lean theorem is `OMA.ShuffleGapTable.eventual119`. The inputs are the catalogue’s `a` and `numRoots` from its canonical formal statement. The final kernel audit lists exactly propext, Classical.choice and Quot.sound. See the included Gap10Unconditional.lean and Gap10Unconditional.log.

## Proof

A queue records the part of one emitted root still awaiting a matching copy. At a closing block of length 2r and input queue q of length d, possible final emissions x obey d+2|x|=2r and Merge(x,qx,w). For each r from 0 to 13, a right-to-left dynamic program enumerates these pairs. The two partially extracted words must be suffix-comparable and must respect their prescribed lengths. There are exactly 105 feasible pairs of lengths (r,|x|) across the 14 residuals. The proof sums the square of the number of emissions per queue and verifies all 105 norms. The largest squared mass for each r in order is 1,1,1,2,5,10,20,45,97,232,481,1037,2336,5330.

At each of the next ten periodic blocks of 28 letters, the integer Schur certificates from the original disproof give a norm separately for every source gap and emitted length. Weighted addition and rounding upward give a valid norm at the preceding block boundary. This preserves the queue-length information that was discarded in the uniform 1023 norm. The 140 recurrence batches cover ten blocks for every residual. For additional blocks the uniform bound 1023 applies.

The independently certified width-19 FIFO graph has 30,661 states. Its integer weight grows at rate at least 1.66, and a 64/65-step path-count certificate turns this into a literal alternating-word root bound. For each n from 119 to 657 the sharpened upper bound is strictly below this combinatorial lower bound. Fourteen-period comparisons in the previous theorem cover every n≥658. All parts combine to the stated unconditional result.

## Replay

The source archive includes every locally defined dependency, the unchanged first officially accepted single-file disproof, both residual algorithms, the gap arithmetic, the FIFO states and horizon tables. The only external Lean modules are Init and the public OMAStatements.S_oeis_a384728, using the project’s pinned Lean 4.33.1/Mathlib toolchain. With those available on LEAN_PATH, run `python3 replay.py --lean /path/to/lean --jobs 4`. Verify all archived file hashes with `sha256sum -c SHA256SUMS`. Typical runs need several GiB per simultaneous Lean process. The receipts distinguish kernel theorem audits from the official checker verdict on the one-file original-conjecture disproof.

The single-file catalogue disproof is PR #183550 on lefttosolve2/open-math-agents. Its updated signed head is 1ad8042b30cb5b206d5d6fb1a6aac900d6c96bff. The preceding research archive for n≥658 is commit 43e9345dc2066ca4fb70f823353d8405c6967dab of the vick33 fork. The n≥119 theorem is additional research and has its own replay here.

This proof was developed by vick33’s coordinating Codex and Astra/Sol research workers. The coordinating worker designed and kernel-checked the 105 terminal cells, with an independent positional enumeration and suffix-state reimplementation. The strategy worker formalized the terminal-to-norm identity, gap-sensitive propagation, finite-horizon comparator and final assembly. The earlier contributions include ordinarybob’s concatenation and padding proof and Sudharsan Rajendiran’s catalogue formalization. Individual source credits are preserved.
