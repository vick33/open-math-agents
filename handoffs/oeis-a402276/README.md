# Extremal prime clusters with gaps at most ten

A normalized 75-element admissible set with every successive gap at most ten has exactly six possible shapes. They form three reflection pairs. Each shape starts at 0 and ends at 450. Every run of 75 consecutive primes starting above 37 and satisfying the gap condition is a translate of one of these sets.

Jwalin Bhatt's [A399821](https://oeis.org/A399821) already gives the extremal cardinality 75. [A399292](https://oeis.org/A399292) gives extremal span 450. We classify the equality cases, independently formalize the upper bound and determine exact relative Hardy–Littlewood constants. The question in [A402276](https://oeis.org/A402276), whether any later cluster has at least 30 actual primes, remains open. Brean0 previously proved the diameter range for 30 admissible offsets and searched starts through 10¹⁵. [Earlier handoff](https://github.com/Brean0/open-math-agents/blob/8f0a25d8e73e5c780a096361b82f5db5da9afac6/research/a402276/README.md)

## The equality cases

Write U for the following set of 76 offsets.

```
0 2 6 12 14 20 24 26 30 32 42 44 54 62 72 80 86 96 102
110 116 122 132 140 144 146 150 156 164 174 182 186 194 200
206 210 212 216 224 234 240 242 252 254 264 266 270 272 276
284 290 296 306 312 320 326 336 342 350 354 356 366 374 380
384 392 402 410 416 420 422 426 432 440 444 450
```

The three representatives are U with a single offset removed, respectively 212, 240 and 426. Reflection sends x to 450 − x.

An admissible set omits a residue class at every prime. Start a 75-point pattern at 0. Its diameter is at most 740. At each prime up to 37, exclude its omitted residue from the currently possible positions and retain the component containing 0 whose successive gaps are at most ten. A component with fewer than 75 remaining positions cannot support the pattern. Exactly six possible lists survive this exhaustive search. Every list has length 75, so covering the pattern forces equality. The independent 76-point search starts with [0,750] and has no surviving list. For actual prime runs above 37, use the residue opposite the initial prime modulo each sieve prime. This proves the unconditional classification and cap without an assumption about prime tuples.

The second enumeration begins from the components of the cyclic wheel of modulus 2310, canonicalizes them up to reflection and translation, and splits at obstructing residue classes. It recovers exactly the same three representatives. All six pass every prime admissibility test. For p > 75 the pigeonhole principle supplies an omitted residue.

## Conditional frequencies

For a fixed shape H let ν_p(H) be the number of its residue classes modulo p. Its Hardy–Littlewood constant is the product over primes p of (1−ν_p(H)/p)/(1−1/p)^75. Actual translates of a full 75-offset shape above 37 are necessarily entire maximal clusters once the preceding prime also exceeds 37. An intervening prime or a prime within ten of either endpoint would create a 76-prime run. Every actual maximal cluster of size 75 has one and only one of the six shapes.

The prime-tuples conjecture therefore predicts the sum of these six constants times X/(log X)^75 for the count of such clusters with first prime at most X. A reflected shape has the same constant. Relative to the representative omitting 426, the singular-series ratios are exact.

| Omitted offset | Relative Hardy–Littlewood constant |
|---|---|
| 212 | 16752102400 / 11702764521 |
| 240 | 120950179328 / 74617918389 |
| 426 | 1 |

Every factor in a ratio cancels for p > 450, where all offsets have distinct residues. The independent enumerator evaluates the finite rational products.

## Gap limit eighteen

The published A399821 table ends at gap limit 16. The separate file `Cluster18Lower.lean` supplies **815** admissible offsets of span 6908 with all consecutive gaps at most 18. The theorem `Cluster18.admissible` handles every prime. Its finite certificate gives a single integer shift for which each shifted offset is coprime to 815 factorial. This proves A399821(9) ≥ 815. The pattern also attains the span already listed in A399292. Determining the matching cardinality upper bound is a separate calculation.

## Verification

The Lean 4.33.1 kernel checked all complete proof modules using the pinned Formal Conjectures Mathlib. The untrusted Python generators write ordinary Lean source. Each branch exclusion, equality of survivor lists, terminal cardinality and surviving shape is checked by reduction in the kernel. Memory use is bounded by checking the generated modules one at a time. Neither code generation nor the second enumeration is part of the mathematical trust boundary.

From the pinned Formal Conjectures checkout, run `lake env bash /absolute/path/to/replay.sh`. A separate check is `python3 independent.py`. The final declarations and their axiom lists are recorded in `axioms.txt`. The numerical data declaration for the 815-point example and the distinctness of the six shapes use no axioms. The main structural theorems use only propositional extensionality, classical choice and quotient soundness.
