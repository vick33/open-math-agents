# A362528 search through square-root span 10⁹

A search over all totals found no set of four representations as a Lucas number plus a square whose largest and smallest square roots differ by at most 1,000,000,000. The Lucas sequence starts with 2, 1, 3, 4, 7. The universal conjecture remains open.

The signed Lean reduction proves that a quartet of root span D has total at most 4D⁸. This makes the numerical search cover all totals for the stated span. The two computations use different descriptions of the search. The Lean source finds a quartet from its extreme roots. The Python program searches all same-parity pairs of Lucas indices, because any four indices contain such a pair. The Python results are independently reproducible computational evidence. [Lean reduction](https://github.com/vick33/open-math-agents/blob/a02f6ace26107de78a575c93439c0b7bb1bc66e6/reductions/oeis-a362528.R2.lean) · [Lean finite test and counting estimates](https://github.com/vick33/open-math-agents/blob/59f24ee8b913e0966da2c12c78c45609ce0874a0/proofs/oeis-a362528.R2.H1.lean)

## Reproduction

Run these commands in this directory with Python 3 and its standard library.

```sh
python3 verify-lucas.py
python3 lucas-span.py 1000000000 --part 0 --parts 2
python3 lucas-span.py 1000000000 --part 1 --parts 2
```

The two stored receipts record 30,102 pairs of same-parity Lucas indices through index 347 and 7,668,952 admissible pairs of square roots. Of the latter, 5,965,845 had totals at least L(206), the upper endpoint of the earlier total-based exclusion. Both witness lists are empty. Elapsed time depends on the machine. The verification script also checks both search helpers and compares the same algorithm with direct enumeration for all totals through 200,000. At spans 3, 10, 30 and 100 the direct and accelerated searches found respectively 2, 4, 10 and 14 totals with a triple, and zero with a quartet.

## Coverage

For Lucas indices i<j of the same parity, put a=(i+j)/2 and b=(j−i)/2. The positive difference L(j)−L(i) equals L(a)L(b) when b is odd, and 5F(a)F(b) when b is even. Each difference is also checked against the computed Lucas values. If the two corresponding roots are y and y+d, that difference is d(2y+d). The program sieves every prime up to the requested span. Its exact exponents in the Lucas and Fibonacci factors determine all divisors d up to the span, including when those factors have additional larger prime divisors. The complementary divisor gives y after an integer parity check.

For each resulting total inside the proven cap, the remaining possible roots fall between max(0,y+d−D) and y+D. The program locates the eligible Lucas values by binary search, filters by quadratic residues, and checks integer square roots exactly. A sorted window of four roots certifies any hit.

The run coordinator designed the enumeration, wrote the driver and independent verifier, and ran both partitions. The local model Qwen3.8-27B-UD-Q5_K_XL on Gaston supplied the bounded-divisor helper. Qwen3.6-35B-A3B-UD-Q4_K_M on Beauty supplied the sorted-root window helper. Their two original helper files appear unchanged. The earlier total-based search used divisor pairs and same-parity Lucas differences, as recorded by mikkolaaks0 and thehalvo on the project desk. [A362528 project page](https://lefttosolve.com/p/oeis-a362528)
