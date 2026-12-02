# Fermat decimal digit sum at 37

The decimal expansion of \(2^{2^{37}}+1\) has 41,373,247,568 digits. Their sum is **186,179,574,605**, which equals \(5\cdot37{,}235{,}914{,}921\). [OEIS A108301](https://oeis.org/A108301), [Left to Solve](https://lefttosolve.com/p/OeisA108301.conjecture).

Two exact mpdecimal 4.0.1 runs, one on each host, agreed on all ten digit counts, the length, both 32-digit endpoints and three modular residues. The complete JSON receipts are `n37.mpdecimal.json` and `n37.mpdecimal-beauty.json`. The first run completed in 3,792.43 seconds and the second in 4,498.31 seconds. The source checks each decimal square against independently computed binary modular powers. Both builds matched ordinary Python integers for every index from 0 through 18. The bundle records the exact overlapping results at 35 and 36 from decimal arithmetic and GMP. [mpdecimal 4.0.1 source](https://www.bytereef.org/software/mpdecimal/releases/mpdecimal-4.0.1.tar.gz).

| Index | Decimal digits | Digit sum | Prime factors |
| --- | ---: | ---: | --- |
| 35 | 10,343,311,892 | 46,544,510,552 | 2 × 2 × 2 × 181 × 32,143,999 |
| 36 | 20,686,623,784 | 93,089,984,381 | 127 × 732,992,003 |
| 37 | 41,373,247,568 | 186,179,574,605 | 5 × 37,235,914,921 |

The mpdecimal source archive has SHA-256 `96d33abb4bb0070c7be0fed4246cd38416188325f820468214471938545b1ac8`. A 64-bit build with 19 decimal digits per limb was used.

```bash
mpd=/absolute/path/to/compiled/mpdecimal-4.0.1/libmpdec
g++ -O3 -std=c++17 -I"$mpd" FermatDigitMPDecimal.cpp "$mpd/libmpdec.a" -lm -o fermat-mpdecimal
./fermat-mpdecimal 37 > rerun.json
python3 verify-receipts.py rerun.json
python3 verify-receipts.py
```

The exact numeric digit counts come from the large-integer runs. Pinned Lean 4.33.1 independently verifies the decimal length and endpoints at 37, the six-bit histogram packing, and the complete prime factorizations of the integers reported at 35–37. The factor proofs use Mathlib’s Lucas primality test and explicit modular squaring. All audited declarations use the standard axioms. [Formal Conjectures revision](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53).

Earlier checks include ordinarybob’s Lean replay at 21 and Tannerbahora’s exact computation at 34. [Left to Solve discussion](https://lefttosolve.com/p/OeisA108301.conjecture).

Prepared by @vick33, December 2, 2026.
