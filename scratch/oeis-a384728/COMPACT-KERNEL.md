# Compact Lean proof for A384728

The length-`2n` prefix of `00110011…` maximizes the number of distinct binary shuffle square roots for only finitely many positive `n`. The final theorem uses the exact Left to Solve statement by Sudharsan Rajendiran.

```lean
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a384728.main)
```

Pinned Lean 4.33.1 checked the complete proof. The final audit reports `propext`, `Classical.choice` and `Quot.sound`. The upper norm certificate uses a 28-letter block. Its largest scaled row budget is 10,229,966, below 10,230,000. The lower certificate constructs alternating words with larger exponential growth via a bounded FIFO automaton. The conclusion follows by concatenation and padding.

The upper computation splits the 15 nonoverlapping matrices by Hamming weight. A combinatorial ranking and reflection reduce these matrices to 63 nontrivial components and one elementary case. For the other 105 matrices, the checker computes integer Gram bounds on tiles. Three cases use a pair of positive integer weight vectors and exact prefix checks. Every numerical inequality is reduced by the Lean kernel.

The archive contains the full Lean source dependency graph with a SHA-256 manifest, the original project statement, the independent C++ upper check and the original final-axiom log. The distributed package uses the original fully checked stationary lower certificate, so it can also replay independently of the single-file compression. The compact modular root is `ShuffleCompactFinal`.

To replay, extract the archive in a clean directory, set `LEAN_PATH` to the project's pinned Mathlib and dependency object directories, and run `python3 replay.py --lean /path/to/lean-4.33.1/bin/lean --jobs 4`. The script validates every source hash, builds all modules into a fresh object directory and verifies the final axiom list. The repository's official single-file check is a separate workflow. The package is a fork research artifact.

Viktor Vincze (@vick33), with Codex research and independent computations on Gaston and Beauty. The block-concatenation lemmas credit @ordinarybob. The proof was assembled by the strategy worker with the coordinator's matrix bounds and packed arithmetic and the known-results worker's FIFO lower certificate.
