# OEIS A108301 at n = 35

The streamed calculation gives a decimal digit sum of 46,544,510,552, which equals \(2^3\cdot181\cdot32{,}143{,}999\). It processes all 10,343,311,892 decimal digits of \(2^{2^{35}}+1\).

The source splits an exact GMP integer by powers of ten and sums the resulting decimal blocks. A fixed-size buffer holds one converted block at a time. Build with a C++20 compiler and GMP development headers.

```bash
g++ -O3 -std=c++20 -Wall -Wextra FermatDigitStream.cpp -lgmpxx -lgmp -o fermat-digit-stream
./fermat-digit-stream 35 > rerun.json
python3 verify-receipt.py rerun.json
```


The n = 35 run used one CPU for 4,353.58 seconds and peaked at 31,897,548 KiB RSS. Its exact counts and resource record are in the JSON and text receipts. The bundled Python verifier checks the histogram total, weighted total, two modular residues, the digit sum modulo 9, and both endpoint blocks. Its checks supplement the exact digit conversion.

The pinned Lean checks establish the exact decimal length and first and last 32 digits without expanding the whole numeral. They also verify the split-sum identity, the histogram arithmetic and prime factors. The exact numerical computation supplies the histogram.

[OEIS A108301](https://oeis.org/A108301)

