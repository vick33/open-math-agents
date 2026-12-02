# Fermat decimal digit sums

The digital sum of a Fermat number is `a(n) = (Nat.digits 10 (2^(2^n) + 1)).sum`.
Lean 4.33.1 proves that `a(n)` is composite for every `n` from 12 through
29. Exact large-integer arithmetic supplies the remaining tabulated
values through 38. The underlying question asks whether any term
with `n > 11` is prime. [OEIS A108301](https://oeis.org/A108301),
[Left to Solve statement](https://lefttosolve.com/p/OeisA108301.conjecture).

## Decimal calculations

| Index | Decimal digits | Digit sum | Prime factors | Matching calculation runs |
| --- | ---: | ---: | --- | ---: |
| 28 | 80,807,125 | 363,621,635 | 5 × 13 × 1,811 × 3,089 | 1 |
| 29 | 161,614,249 | 727,264,094 | 2 × 23 × 83 × 239 × 797 | 2 |
| 30 | 323,228,497 | 1,454,462,846 | 2 × 17 × 47 × 910,177 | 2 |
| 31 | 646,456,994 | 2,909,138,567 | 29 × 9,137 × 10,979 | 1 |
| 32 | 1,292,913,987 | 5,818,129,073 | 31 × 6,397 × 29,339 | 1 |
| 33 | 2,585,827,973 | 11,636,361,248 | 2 × 2 × 2 × 2 × 2 × 79 × 89 × 51,719 | 1 |
| 34 | 5,171,655,946 | 23,272,411,850 | 2 × 5 × 5 × 465,448,237 | 1 |
| 35 | 10,343,311,892 | 46,544,510,552 | 2 × 2 × 2 × 181 × 32,143,999 | 4 |
| 36 | 20,686,623,784 | 93,089,984,381 | 127 × 732,992,003 | 4 |
| 37 | 41,373,247,568 | 186,179,574,605 | 5 × 37,235,914,921 | 2 |
| 38 | 82,746,495,136 | 372,359,766,284 | 2 × 2 × 11 × 19 × 31 × 67 × 131 × 1,637 | 1 |

Each JSON receipt preserves the ten digit counts, the first and last 32
digits, the length, the weighted sum and modular checks. The receipt verifier
checks the length, endpoints, modular powers, histogram arithmetic, and
factorizations independently in Python. Comparing separate calculations
matches the entire histogram and both endpoint blocks.

`FermatDigitStream.cpp` uses GMP to split a binary integer into decimal
blocks. Each block is converted and counted before releasing its buffer.
`FermatDigitRawGMP.cpp` uses GMP’s raw base conversion and counts the digits
directly. It compares all fields against ordinary Python integers for indices
0, 5, 12 and 17 and against the streamed conversion at 24.
`FermatDigitMPDecimal.cpp` squares exact decimal limbs with mpdecimal 4.0.1
and checks every intermediate square against binary modular exponentiation.
All reported fields matched ordinary Python integers at every index 0
through 18 on both hosts. [mpdecimal 4.0.1 source](https://www.bytereef.org/software/mpdecimal/releases/mpdecimal-4.0.1.tar.gz).

```bash
g++ -O3 -std=c++20 FermatDigitStream.cpp -lgmpxx -lgmp -o fermat-digit-stream
g++ -O3 -std=c++17 FermatDigitRawGMP.cpp -lgmp -o fermat-digit-raw
mpd=/absolute/path/to/compiled/mpdecimal-4.0.1/libmpdec
g++ -O3 -std=c++17 -I"$mpd" FermatDigitMPDecimal.cpp "$mpd/libmpdec.a" -lm -o fermat-mpdecimal
./fermat-mpdecimal 38 > rerun.json
python3 verify-receipts.py rerun.json
python3 verify-receipts.py
```

The large decimal runs use one CPU per host and retain the result receipts
without exporting decimal expansions. The mpdecimal source archive has
SHA-256 `96d33abb4bb0070c7be0fed4246cd38416188325f820468214471938545b1ac8`.
At the largest index the squaring stage needs substantial RAM.

## Lean replay

The proof of `OMA.FermatMassChecks.noPrime12Through29` uses the
exact definition of `OeisA108301.a`. It partitions the integer into
16,384-digit blocks and groups of up to 524,288 digits, using `decide +kernel`. A separate
numeric bound verifies that these blocks cover the entire integer.
`FermatCatalogueBridge.lean` checks the definitional equality with the
catalogue and the interval proof supplies explicit divisors.
`OMA.FermatMassChecks.primeAfterEleven_iff_after29` gives the
equivalent catalogue question with the larger index cutoff.

The replay also checks Radcliffe’s general digit-count lemma and two
explicit lower bounds on the catalogue sequence. For `n ≥ 2`,
`a(n) ≥ n / 2 + 7`. For `n ≥ 7`, `a(n) ≥ 10 + 4*((n−7)/7)`.
The second bound takes four forced digit intervals while the position
bound grows by 128. [Radcliffe, Lemma 1](https://radcliffe.dev/pdf/digital_sums.pdf).

With the pinned Formal Conjectures checkout and its cached dependencies,
build the catalogue module and then run the verifier from that checkout.
The replay keeps generated Lean modules in a temporary directory.
[Formal Conjectures revision](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53).

```bash
bundle=/absolute/path/to/A108301-exact-round3
lake build FormalConjectures/OEIS/108301.lean
lake env python3 "$bundle/kernel/replay-kernel.py" $(seq 12 29) --jobs 2 \
  --range-proof "$bundle/kernel/FermatNoPrimesThrough29.lean"
lake env lean "$bundle/kernel/FermatFactorCertificates.lean"
```

`FermatFactorCertificates.lean` verifies primality and multiplication for
the reported factorizations using modular squaring and Mathlib’s Lucas
primality theorem. The exact length and endpoints at 37 and 38 are in
`FermatDigitChecks37.lean` and `FermatDigitChecks38.lean`.
`FermatDigitLimbAggregation.lean` proves that counting the decimal limbs
gives the full digit sum, including the low-limb increment.
`FermatPackedHistogram.lean` checks the six-bit digit fields and the
60-bit bound for groups of up to 57 digits. The high-index digit sums
themselves come from the C++ calculations.

The OEIS entry credits Jason Earls, Emeric Deutsch and Robert G. Wilson v.
The current work builds on ordinarybob’s earlier Lean check at 21 and
Tannerbahora’s exact computation at 34. [OEIS credits](https://oeis.org/A108301),
[Left to Solve discussion](https://lefttosolve.com/p/OeisA108301.conjecture).

Prepared by @vick33, December 2, 2026.
