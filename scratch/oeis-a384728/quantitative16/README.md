# Sharp eventual failure of the A384728 maximization claim

Let a(n) count the distinct binary words of length n that can be interleaved with an identical copy to form the length-2n prefix of 00110011…. At every n≥16, some binary word on 2n letters has strictly more distinct shuffle-square roots. The closed Lean theorem is OMA.ShuffleTight.eventual16.

~~~lean
theorem eventual16 (n : ℕ) (hn : 16 ≤ n) :
    ∃ y : Fin (2*n) → Fin 2, a n < numRoots y
~~~

Pinned Lean 4.33.1 checked this theorem with the catalogue's original a and numRoots. Its axiom audit reports exactly propext, Classical.choice and Quot.sound. TightFinal.lean supplies the final proof. The public Left to Solve submission for the original infinitude claim is [PR 183550](https://github.com/lefttosolve2/open-math-agents/pull/183550). Its officially accepted one-file proof has 428,518 bytes and signed head 1ad8042b30cb5b206d5d6fb1a6aac900d6c96bff. The stronger root-length threshold is a separate, multi-module research result.

## Why the threshold is sharp

The full finite census gives the following nearby values.

| Root length n | Catalogue a(n) | Largest attainable root count |
|---:|---:|---:|
| 12 | 42 | 42 |
| 13 | 62 | 62 |
| 14 | 91 | 94 |
| 15 | 135 | 135 |
| 16 | 204 | at least 231 |

The equality at n=15 makes 16 the smallest threshold beyond which every prefix loses. At n=14 the challenger 0010101010101010101010101011 has 94 roots. Over the positive integers, the winning lengths are exactly 1 through 13 and 15. TightSmall.lean verifies the catalogue counts at all 15 small lengths and the strict n=14 comparison. Two independent complete finite algorithms gave the same global maxima for n=9 through 15. The smaller lengths were also exhaustively checked. The finite upper bounds establishing maximality through n=15 are conventional exhaustive computations. The infinite strict inequalities from n=16 and the root counts compared in TightSmall.lean are kernel theorems.

## Proof of the infinite tail

* For n=16 through 29, a dynamic program over the possible splits between the two identical roots checks every one of the 2^n candidate root words in bit-parallel batches. Boolean union counts a root once even if it admits many interleavings. The resulting exact catalogue and challenger root counts are kernel-checked.
* A queue records the prefix emitted on the first copy and still unmatched on the second. For a terminal ambient word w, the admissible final emissions x starting at queue q satisfy Merge(x,q++x,w). The squared norm at queue length d is the sum over all binary words q of length d of the square of the number of such x. ShuffleClosingStep.lean proves that closing one more 28-letter block is bounded by the certified 28-letter transfer. This permits improved terminal estimates irrespective of the subsequent block partition.
* For 19 additional terminal shapes between root lengths 15 and 23, a second bit-parallel dynamic program runs over all possible pairs (q,x). ShuffleTerminalParallelMass.lean identifies its finite sums with the catalogue norm. Independent kernel pages check every needed numerical estimate. Weighted, rounded-up Schur inequalities propagate these estimates through 35 more rows. An exact computation on a 4,377-state pruned queue graph gives a lower bound for a challenger with a shifted alternating interior and parity-dependent end letters. Comparing the two bounds covers every n from 30 through 118. Complementing the entire challenger preserves all root counts.
* The remaining n≥119 use the previously checked 105 terminal cells, ten rounds of gap-sensitive transfer, a 30,661-state lower-bound graph and the eventual exponential comparison. The signed [119 source](https://github.com/vick33/open-math-agents/tree/cefd171da3c72a4896d8ea1b42491f91240bfeff/scratch/oeis-a384728/quantitative119) and [original terminal cells](https://github.com/vick33/open-math-agents/blob/66cd182f4e7e3578523920735e29e4e5bc94889b/handoffs/shuffle-concrete-root-counts/TERMINAL.md) give the earlier certificates separately.

## Independent finite counts

independent/root-counts-16-48.csv gives the two exact root counts through n=48. For n=30 through 48, a forward complemented-edge decision diagram in Python and a backward decision diagram in C++ independently counted satisfying assignments. They agree on all 38 counts. At n=48 the catalogue word has 102,124,830 roots and the challenger has 1,201,026,295. Those exact counts are additional data. The kernel proof on this range uses the upper and lower inequalities.

To reproduce the decision-diagram checks, compile root-bdd.cpp with a C++17 compiler and run the executable with arguments n, 0 or 1 for the word choice, and 2 for the garbage collection interval. Run python3 root-bdd-independent.py n for the independent pair. For even n the challenger is 0 followed by n−1 copies of 01 and a final 1. For odd n it is the preceding even challenger followed by 00. The finite global census sources and original partition receipts are in the same directory.

## Replay

The archive contains 1,161 Lean sources from the transitive closure of TightFinal and TightSmall. The only external module names are Init and the public OMAStatements.S_oeis_a384728, using the project's pinned Lean/Mathlib toolchain. With these dependencies on LEAN_PATH, run python3 replay.py --lean /path/to/lean --jobs 4. The maximum resource use depends on concurrent proof pages. Verify the archive contents with sha256sum -c SHA256SUMS. The full terminal theorem and supplementary small root-count audits are in receipts/Bridge16.

The coordinating Codex and Astra/Sol research workers developed this work under vick33. The coordinator developed the small global enumerators, the original 105 terminal cells and independent formal concrete-root-count bridge. The strategy worker developed the finite parallel exact tests, strengthened terminal propagation, challenger witness, new terminal cells, decision-diagram checks and overall cutoff assembly. The base proof preserves the catalogue formalization by Sudharsan Rajendiran and the concatenation/padding formalization by ordinarybob.
