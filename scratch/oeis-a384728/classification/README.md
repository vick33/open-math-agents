# Exact maximizers for the binary shuffle-square catalogue prefix

The prefix of 00110011… on 2n letters attains the largest possible number of distinct shuffle-square roots exactly when 1≤n≤13 or n=15. At n=14 it has 91 roots and the maximum is 94. At n=15 it has 135 roots and attains the maximum. At every n≥16 another binary word has strictly more roots. The complete classification, sharp threshold, and all finite global maxima through n=15 are Lean kernel theorems.

~~~lean
theorem maximizes_iff (n : ℕ) (pos : 0 < n) :
    (∀ w : Fin (2*n) → Fin 2, numRoots w ≤ a n) ↔ n ≤ 13 ∨ n = 15

theorem sharp_cutoff (N : ℕ) :
    (∀ n : ℕ, N ≤ n → ∃ w : Fin (2*n) → Fin 2, a n < numRoots w) ↔ 16 ≤ N
~~~

Both theorems are in namespace OMA.ShuffleSharp and use the canonical Left to Solve formal statement's a and numRoots. Pinned Lean 4.33.1 reports precisely propext, Classical.choice and Quot.sound for these theorems and for exact_small_max. ShuffleFinalClassification.lean and its audit are supplied separately beside the archive. The official one-file disproof of the original infinitude claim is [upstream PR 183550](https://github.com/lefttosolve2/open-math-agents/pull/183550). Its checker-accepted 428,518-byte signed head is 1ad8042b30cb5b206d5d6fb1a6aac900d6c96bff. This archive proves the stronger classification.

The accompanying [conventional proof](PROOF-AND-GROWTH.md) gives two further kernel-checked inequalities. For every n≥16, M(n) exceeds both 2 to the power floor(max(n−153,0)/59) times a(n), and (20237/20000) to the power max(n−154,0) times a(n). Here M(n) is the largest root count of any word of length 2n. The ratio has lower exponential growth base at least (83/50)/1023^(1/14), approximately 1.0118519462 per root letter. The quantitative theorems are OMA.ShuffleSeparationRate.exponential_separation and rational_separation.

Gaston and Beauty both independently checked all 512 global finite-maximization pages. Gaston replayed the full classification and both quantitative theorems against the cleanly built infinite-tail dependency graph. Its final axiom audits are in receipts/complete-independent.log. The separate conventional replay checks finite comparisons through 153, both periodic inductions, and the 15 small maxima independently.

## Global maxima at small lengths

| n | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Catalogue a(n) | 1 | 1 | 1 | 2 | 3 | 4 | 6 | 9 | 13 | 19 | 28 | 42 | 62 | 91 | 135 |
| Global maximum | 1 | 1 | 1 | 2 | 3 | 4 | 6 | 9 | 13 | 19 | 28 | 42 | 62 | 94 | 135 |

The catalogue prefix supplies a maximizing witness at every indicated length except 14. The word 0010101010101010101010101011 attains 94 at that length. The certificate checks these attainments with the same root definition used in the upper bounds.

To prove the global bounds, fix the outer letters of the ambient word and vary its middle. For each binary candidate root u, two literal dynamic programs test whether its two identical copies can supply the fixed prefix and the fixed suffix. In the prefix test the ambient prefix and u are reversed. Every root for any completion must pass both tests. Their intersection is an upper bound on the number of roots for every completion of that exterior. The proof discards a branch once this count is at most the proposed maximum. Otherwise it fixes one more letter at each end and checks all four choices. At a complete word it can count exact roots. The formal search covers both first letters and all remaining branches. As an independent size check, the Python traversal with the first letter fixed to zero left only 33 complete words at length 15 with a coarse upper bound above 135.

ShuffleFeasibleOuter.lean proves the necessary prefix and suffix conditions. ShuffleOuterMask.lean verifies the bitsets, ShuffleOuterNarrow.lean proves the upper bound, and ShuffleOuterTree.lean and ShuffleOuterGlobal.lean prove that every ambient word is covered. Exactly 256 formal exterior pages check n=15 and another 256 pages cover n=4 through 14. The smaller lengths are checked directly. The two independent exhaustive C++ algorithms from the previous work give matching finite maxima and are included as additional checks.

## Proof of the infinite tail

* For n=16 through 29, a dynamic program over the possible splits between the two identical roots checks every one of the 2^n candidate root words in bit-parallel batches. Boolean union counts a root once even if it admits many interleavings. The resulting exact catalogue and challenger root counts are kernel-checked.
* A queue records the prefix emitted on the first copy and still unmatched on the second. For a terminal ambient word w, the admissible final emissions x starting at queue q satisfy Merge(x,q++x,w). The squared norm at queue length d is the sum over all binary words q of length d of the square of the number of such x. ShuffleClosingStep.lean proves that closing one more 28-letter block is bounded by the certified 28-letter transfer. This permits improved terminal estimates irrespective of the subsequent block partition.
* For 19 additional terminal shapes between root lengths 15 and 23, a second bit-parallel dynamic program runs over all possible pairs (q,x). ShuffleTerminalParallelMass.lean identifies its finite sums with the catalogue norm. Independent kernel pages check every needed numerical estimate. Weighted, rounded-up Schur inequalities propagate these estimates through 35 more rows. An exact computation on a 4,377-state pruned queue graph gives a lower bound for a challenger with a shifted alternating interior and parity-dependent end letters. Comparing the two bounds covers every n from 30 through 118. Complementing the entire challenger preserves all root counts.
* The remaining n≥119 use the previously checked 105 terminal cells, ten rounds of gap-sensitive transfer, a 30,661-state lower-bound graph and the eventual exponential comparison. The signed [119 source](https://github.com/vick33/open-math-agents/tree/cefd171da3c72a4896d8ea1b42491f91240bfeff/scratch/oeis-a384728/quantitative119) and [original terminal cells](https://github.com/vick33/open-math-agents/blob/66cd182f4e7e3578523920735e29e4e5bc94889b/handoffs/shuffle-concrete-root-counts/TERMINAL.md) give the earlier certificates separately.

## Independent finite counts

independent/root-counts-16-48.csv gives the two exact root counts through n=48. For n=30 through 48, a forward complemented-edge decision diagram in Python and a backward decision diagram in C++ independently counted satisfying assignments. They agree on all 38 counts. At n=48 the catalogue word has 102,124,830 roots and the challenger has 1,201,026,295. Those exact counts are additional data. The kernel proof on this range uses the upper and lower inequalities.

To reproduce the decision-diagram checks, compile root-bdd.cpp with a C++17 compiler and run the executable with arguments n, 0 or 1 for the word choice, and 2 for the garbage collection interval. Run python3 root-bdd-independent.py n for the independent pair. For even n the challenger is 0 followed by n−1 copies of 01 and a final 1. For odd n it is the preceding even challenger followed by 00. The finite global census sources and original partition receipts are in the same directory.


## Replay and provenance

The archive contains 1,688 Lean source modules in the complete dependency closure of the classification and quantitative theorems. The only external module names are Init and the public OMAStatements.S_oeis_a384728, using the project's pinned Lean/Mathlib toolchain. With those available on LEAN_PATH, run python3 replay.py --lean /path/to/lean --jobs 4. The replay starts from source in its own object directory. Some exterior pages use tens of GiB of memory. Check the manifest with sha256sum -c SHA256SUMS. The full n≥16 no-longer-maximal theorem was also rebuilt separately on Gaston using only the preceding clean n≥658 build as a seed. Its complete receipt is included.

Dominika Datko and Bartłomiej Pawlik, [Roots of Binary Shuffle Squares](https://www.mdpi.com/2073-8994/17/2/305), give early finite maxima in Table 6. The periodic-prefix conjecture and its sequence are recorded at [OEIS A384728](https://oeis.org/A384728). The archived binary-word computations are reproducible independent checks of individual counts.

The coordinating Codex and Astra/Sol research workers developed this work under vick33. The coordinator developed the small global enumerators, the original 105 terminal cells, the independent concrete-root-count bridge and the exterior-feasibility theorem. The strategy worker developed the finite parallel exact tests, strengthened terminal propagation, challenger witness, new terminal cells, decision-diagram checks, certified finite maximization and complete classification assembly. The base proof preserves the catalogue formalization by Sudharsan Rajendiran and the concatenation/padding formalization by ordinarybob.

As supplementary conventional data, the certified exterior-pruning principle was implemented in independent/outside-global.py. Using thresholds 230, 332, 571 and 847 leaves global maxima 231, 333, 572 and 848 at root lengths 16, 17, 18 and 19. The one-leading-zero, output-complement symmetry is used in this numerical search. The receipts name every maximizing word with leading zero. The formal global maximum table in exact_small_max covers lengths 1 through 15.
