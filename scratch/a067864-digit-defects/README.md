# Digit sums of powers of six

OEIS A067864 lists the positive exponents k dividing the decimal digit sum S(6^k). The known list is 1, 3, 9, 18, 90. Sean A. Irvine recorded an exhaustive search through 100,000. Value-DD isolated the possible integer multipliers and their congruence restrictions. [OEIS](https://oeis.org/A067864) · [Upstream reduction](https://github.com/lefttosolve2/open-math-agents/pull/129074)

## Lean results

If S(6^k) = 7k and k ≥ 90,000, each of the 77 exponents k through k + 76 has digit sum greater than six times its exponent. Every sequence member in this interval also has multiplier seven and differs from k by a multiple of nine.

If k ≥ 1,400,000, at least one aligned 231-digit block of such a power consists entirely of nines. The blocks start at decimal positions 0, 231, 462, and so forth, counting from the units digit. For any positive integer divisible by 2^(i+m), a run of m nines starting at position i requires 2^m ≤ 5^i.

The proof uses 6^595 < 10^463. For a < 10^d and t > 0, it proves 9d ≤ S(at) + S(t)(9d − S(a)). Applied to t = 6^h, this bounds digit-sum losses for small shifts. The Lean file imports Mathlib and was kernel checked with Lean 4.33.1 under the pinned project environment. The seven audited theorems use only propext, Classical.choice and Quot.sound.

## Exact finite search

The first five members remain the only ones through 5,000,000. The sum of k S(6^k) over positive multiples of three up to that bound, reduced modulo 2^64, is 11740956747985398001.

The first program multiplies a full expansion in base 10^8 by 216 at each step. The second keeps an independent expansion in base 10^9, advancing nine exponents at once and computing the intervening powers from separate products. The theorem admissible_multiple_three proves the filter used by both programs. For k ≥ 2, the sum is divisible by nine and lies strictly between 0 and 9k, so any member must have 3 dividing k. Both implementations include k = 1 separately.

Compile each C file with a C11 compiler and optimization enabled. Run each executable with the single integer argument 5000000. Each program prints every member and the final checksum.

The exhaustive computation used the C programs. The structural results and the search filter were proved in Lean. Finiteness of the full sequence remains open.
