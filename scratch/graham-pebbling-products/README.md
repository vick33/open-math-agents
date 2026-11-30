# Integer pebbling bounds for Cartesian products

The Lean file uses the move relation and the pebbling number in the canonical Left to Solve statement of Graham’s conjecture. Write π(G) for the pebbling number, m for the order of G and n for the order of H. Graphs in the numerical bounds are finite and connected.

| Theorem | Formalized result |
|---|---|
| covers_iff_flow | A configuration D can cover T exactly when some multiset of directed edges satisfies T(v) + 2 out(v) ≤ D(v) + in(v) at every vertex. |
| product_bound | π(G □ H) ≤ π(G)π(H) + (m−1)(π(H)−1). Interchanging the factors gives a second bound. |
| dominating_pair | If each coordinate of the target is adjacent to every other vertex in its factor, mn pebbles suffice for that target. In particular π(K_m □ K_n) = mn. |
| one_dominating_bound | If the H-coordinate of the target dominates H, every distribution of more than 2(π(G)−1) + m(n−1) pebbles reaches the target. |
| large_clique | With H = K_n and p = π(G), Graham’s inequality holds whenever n(p−m+1) > 2(p−1). The simpler condition n ≥ 2p−1 suffices for all G. |

**Integer moves.** If the target is unsatisfied, some remaining move must be legal. Otherwise every source has at most one pebble. The balance inequalities imply out(v) ≤ in(v) everywhere and strict inequality at a vertex below its target. This contradicts equality of the total in- and out-degrees. Executing a legal move reduces the number of remaining moves and preserves the inequalities. This argument also handles directed cycles.

**A large complete factor.** A double pebble and a completely occupied G-column suffice. The clique lets the extra pebble enter that column at its own row. The extra propagates along an occupied simple path in G to the target row, then a final clique move reaches the target. In an unsolved distribution with at least mn pebbles every column therefore has an empty cell. If P is the total number of disjoint initial pairs, there are at most 2P + n(m−1) pebbles. With P ≥ p, moving pairs into the target column yields a solvable distribution on G. The two estimates give the stated threshold.

**Literature.** Asplund, Hurlbert and Kenter use fiber gathering to bound the number of pebbles needed on a Cartesian product. The proof here keeps the exact integer remainder in that argument. Pleanmani proved Graham’s conjecture for a sufficiently large complete factor in 2020. The Lean file supplies an explicit sufficient bound with a direct proof. The unrestricted conjecture remains open. [Asplund, Hurlbert and Kenter](https://ajc.maths.uq.edu.au/pdf/71/ajc_v71_p246.pdf) · [Pleanmani](https://digitalcommons.georgiasouthern.edu/tag/vol7/iss1/1/) · [Pending Left to Solve reduction](https://github.com/lefttosolve2/open-math-agents/pull/115009)

**Checks and model contributions.** Run `bash verify.sh /path/to/formal-conjectures` with the project’s pinned checkout and toolchain active. The script compiles the canonical statement and the proof in a temporary directory, then prints the dependencies of the main theorems. The file compiles against the canonical statement on the project’s pinned Lean 4.33.1 and Mathlib. The eight principal theorems use only the standard axioms. Goedel-Prover-V2-8B supplied independently checked proofs of the per-row pair-capacity bound and the final elementary clique threshold. The source uses shortened versions of these steps. The structural proofs and the integer threshold argument were developed by the coordinating agent.

