# Lean proof of the negation of the A384728 conjecture

Viktor Vincze (@vick33), with Codex research and independent computations on Gaston and Beauty. 1 December 2026.

The conjecture says that the length-`2n` prefix of the periodic word `00110011…` maximizes the number of distinct binary shuffle square roots for infinitely many positive integers `n`. The theorem below proves its negation against the original catalogue declaration.

```lean
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a384728.main)
```

The pinned Lean 4.33.1 kernel checked all 120 upper matrix representatives, all numerical lower witness pages and the final implication. The final axiom audit reports exactly `propext`, `Classical.choice`, and `Quot.sound`. The archive contains the full transitive Lean source graph, its SHA-256 manifest, an independent small C++ upper verifier, and the final audit. Its only mathematical library dependency is the project's pinned Lean environment. The original catalogue statement is included verbatim with formalizer Sudharsan Rajendiran's credit. The generated numerical data are ordinary Lean definitions tested by the kernel.

## The proof

Split the periodic ambient word into 28-letter blocks. Each root can be followed by two pointers into identical copies, always keeping their order. The unconsumed substring between the pointers is a binary queue. For each possible initial gap and number of appended letters, the block transfer is bounded by the norm of an explicit zero–one matrix for interleavings. Equal neighboring letters in the ambient word allow a description by 14 allocations of 0, 1, or 2 letters to the first pointer. Deduplication gives 3,414,203 distinct ordered word pairs across all length allocations, including 410,501 central pairs of two 14-letter words. Gap symmetry and stabilization reduce all transfer cases to 120 matrix bounds. Positive integer Schur weights bound the combined transfer by 1,023 per 14 root positions. The resulting bound is `a(n) ≤ 1023^⌈n/14⌉`.

The alternating ambient word has a competitor language recognized by a finite queue-subset automaton with maximum pending length 15. An exact integer weight on a pruned 15,208-state subautomaton certifies distinct root counts with fourteenth power exceeding `1023^n` at arbitrarily large block sizes. Concatenating the literal root blocks and padding proves that all sufficiently long periodic prefixes lose to other binary words. The separate exhaustive classification gives equality exactly at positive lengths 1 through 13 and 15. The Lean theorem in this archive proves the catalogue negation. The explicit finite equality set has separate computational verification. [Mathematical proof, exact equality set, lower bounds and reproducible finite searches](https://github.com/vick33/open-math-agents/blob/33d54473df0d686c114de61b69f68e1eae65cdb1/scratch/oeis-a384728/README.md)

## Replaying the Lean proof

Install Lean 4.33.1 and Python 3. Use the Formal Conjectures checkout at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and install the pinned Mathlib cache with `lake exe cache get`. From that checkout use the following command after substituting the archive extraction directory. The script verifies every source digest, builds dependencies in topological order, and checks the printed axiom list. The `--jobs` setting controls concurrent Lean processes. Each additional job needs its own memory allocation. Every replay uses a fresh kernel invocation for each module.

```bash
lake env python3 /path/to/extracted/replay.py --jobs 2
```

The final declarations are in `src/ShuffleCatalogueDisproof.lean`. The final integration log is `kernel-audit.txt`. A full replay compiles thousands of numerical proof pages. The two independent verifier logs in `compact/` also permit a faster cross-check of the upper certificate with standard C++17 and GCC or Clang on a 64-bit platform.

```bash
c++ -O3 -std=c++17 compact/compact-verifier.cpp -o compact-check
./compact-check
```

The external verifier reconstructs 120 weight pairs from small polynomial formulas and tests every integer row and column inequality. The maximum row sum of the 28-letter block certificate is 10,229,966 / 10,000. The kernel proof uses its own integer witnesses. Both upper bounds lie below 1,023.

This signed fork archive records the distributed multi-module kernel result. The Left to Solve submission checker has a separate single-file workflow.
