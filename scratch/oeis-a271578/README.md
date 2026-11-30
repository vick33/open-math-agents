# Prescribed sums of prime 4 × 4 magic squares

Every sufficiently large even integer is the sum of each row, column and diagonal of a square of sixteen distinct positive primes. The written proof gives the fixed-sum asymptotic and the exact local factors. The exact conjecture above 152 remains open. [Proof and references](proof.md) · [Lean reduction](https://github.com/vick33/open-math-agents/blob/839d8eaf806e4bc973a0e6a6ce688c93b1bfb39c/reductions/oeis-a271578.R2.lean)

[All orders n ≥ 4, with fixed-sum asymptotics](all-orders.md) · [Officially checked Lean certificates for the first 4,924 even sums](https://github.com/vick33/open-math-agents/blob/30245eaf0e9b8f3bc9e262d4ed28ec2a0bf2ec1f/proofs/oeis-a271578.R2.H2.lean)

## Verified finite ranges

The witness table contains a full row-major matrix for each of the 49,924 even sums from 154 to 100,000. Its SHA-256 is `86a3d44e9594d44ecdadc7575090a0be1a6142454874d5fd9dc1c1bed370901f`. The smaller table of 4,924 even sums through 10,000 has SHA-256 `17712d73b35280f4cce310a5387d7885a22408a026cc1f053a86a1774ad14f20`. Both files were checked by primality trial division and by an independent sieve. The following commands verify the supplied matrices.

```sh
python3 verify-magic.py magic-witnesses-10000.json
python3 verify-magic.py magic-witnesses-100000.json
```

The reproducible generator combines base squares with permutations of four disjoint one-per-line masks. Small base squares are provided in `magic-seeds.txt`. To regenerate them and run the witness search, execute the following commands in a working copy. The generator has a time budget and reports uncovered sums explicitly. Verification of the supplied certificates has no time-dependent stopping criterion.

```sh
c++ -O3 -std=c++17 magic-base.cpp -o magic-base
./magic-base 154 350 > magic-seeds.txt
python3 magic-sums.py 100000
```

## Exhaustive endpoint check

The exact enumerator found zero squares of line sum 152. It enumerates all 4,032 ordered possible top rows of distinct odd primes and all 7,112,448 disjoint ordered choices for the first two rows. A row containing 2 has odd sum, so these rows cover every possibility. Write the first two rows as `a b c d` and `e f g h`, the third as `i j k l`, and the line sum as S. The diagonal and column equalities imply `j = i+a+e-d-g` and `k = l+d+h-a-f`. The third row sum then determines `i+l = (S-(a+e-d-g)-(d+h-a-f))/2`. For every first third-row prime i, these equations fix the complete last two rows. All four entries i,j,k,l must be odd, so i+l must be even. The program checks primality and pairwise distinctness for all 138,094,632 candidate choices with i positive and below the first-column remainder. [Enumeration receipt](magic-exact152.json)

```sh
c++ -O3 -std=c++17 magic-exact.cpp -o magic-exact
./magic-exact 152
```

A second complete enumeration allowed all primes, including 2, and indexed disjoint pairs of rows by cumulative column and diagonal sums. It checked 42,184 signature matches at sum 152 and found zero fully disjoint boards. As a positive control it counted exactly 480 ordered squares at sum 154. The five stored sums suffice because the fourth column is forced by the total row sums. [Independent implementation](magic-meet.cpp)

```sh
c++ -O3 -std=c++17 magic-meet.cpp -o magic-meet
./magic-meet 152
./magic-meet 154
```

## Singular series

The two partitions enumerate subsets of cells over each odd prime up to 1024 and at the generic prime 1031. They compute exact ranks with an independent randomized differential test. A separate direct enumeration at 3, 5, 7 and 11 checks both the zero and nonzero targets. The proof explains the Hadamard bound covering every larger prime. [Coefficient tables and direct results](magic-singular-series.json)

```sh
c++ -O3 -std=c++17 local-factors.cpp -o local-factors
c++ -O3 -std=c++17 local-direct.cpp -o local-direct
./local-factors 0 2 > magic-local-0.txt
./local-factors 1 2 > magic-local-1.txt
./local-direct > magic-local-direct.txt
python3 check-factors.py
```

The coordinator designed and tested the searches. Gaston's Qwen3.8-27B-UD-Q5_K_XL wrote the shift-mask and modular row-insertion helpers. Beauty's Qwen3.6-35B-A3B-UD-Q4_K_M wrote the independent witness validator. Their helper sources appear alongside the drivers.
