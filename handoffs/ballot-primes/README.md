# Ballot primes through 100 billion

Scan the ordinary unpadded binary expansion of a positive prime from its least significant end. Count a one as +1 and a zero as −1. The prime qualifies when every running total is nonnegative. At 100 billion exactly **1,100,595,411 of 4,118,054,813 primes** qualify. Equality at zero is allowed, and the prime 2 fails.

| Upper limit | Primes | Ballot primes |
|---:|---:|---:|
| 100,000,000 | 5,761,455 | 1,819,403 |
| 1,000,000,000 | 50,847,534 | 15,002,667 |
| 10,000,000,000 | 455,052,511 | 125,218,461 |
| 100,000,000,000 | 4,118,054,813 | 1,100,595,411 |

The output contains the 47 distinct powers of two or ten from 2 through 100 billion. Each line starts with the inclusive cutoff, prime count and qualifying count. Each later term records bit length, final excess and frequency as three integers separated by colons. Omitted bins are zero. [All counts and histograms](ballot-full.log)

Gaston used an odd-only segmented sieve and a byte lookup scanning from the low bits. Beauty used a full-integer segmented sieve and scanned each prime from the high bits, checking whether a prefix exceeds the final excess. The two outputs have identical SHA-256 digests, 7c3b310c0caee7909586073a291b99b18e1917ec989d107943be2954df42be25. The code checks both predicates on the first 200,000 numbers and on another 200,000 seeded inputs before starting either census. The computation concerns the finite range and can be compared with the asymptotic work on A350577. [Left to Solve problem](https://lefttosolve.com/p/oeis-a350577)

To reproduce both runs, compile the same driver with the included helper files and run each mode.

~~~sh
g++ -O3 -march=native -std=c++17 -fopenmp ballot-census.cpp -o census
OMP_NUM_THREADS=6 ./census 100000000000 1 > odd.log
OMP_NUM_THREADS=4 ./census 100000000000 0 > full.log
cmp odd.log full.log
sha256sum full.log
~~~
