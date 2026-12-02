# A single-file Lean disproof of the A384728 conjecture

For a binary word of length `2n`, a shuffle square root is a word of length `n` that can be read on both halves of a partition of the positions, in their original order. The conjecture asks whether the `00110011…` prefix has as many distinct roots as every other word for infinitely many positive lengths. This proof shows that the set of such lengths is finite.

The 513,552-byte source `oeis-a384728.lean` proves the literal catalogue negation `OMA.disproof : ¬ (type_of% @OMA.S_oeis_a384728.main)`. Its sole import is the canonical project statement. SHA-256 is `3b65478c73e5abbbea7a48204fec1b443fec134400b9a4261a1c145bd3e09881`.

A fresh pinned Lean 4.33.1 process on Beauty compiled the entire source. An independent invocation imported its object and printed exactly `propext, Classical.choice, Quot.sound` as its axioms. The compile and separate axiom audit took 1,453.94 seconds, with a sampled compile peak of 10,163,264 KiB anonymous memory. The project's lint accepted the proof file, including its type, polarity, import and size. The source and raw receipts here identify this single-file replay separately from any official desk verdict.

The upper argument bounds the root count of the `0011…` prefix by powers of 1023 on 28-letter blocks. The lower argument certifies a larger exponential rate for alternating ambient words using a finite automaton. The computation uses checked integer inequalities. The parent commit contains the independently replayed 327-module proof, a mathematical outline, and a second implementation for its upper bound.

Credit goes to Viktor Vincze (@vick33) and the Codex research workers, the catalogue statement author Sudharsan Rajendiran, and @ordinarybob for the block-concatenation lemmas.
