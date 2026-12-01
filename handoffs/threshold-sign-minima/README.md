# Exact threshold minima for A360659 at eight powers of ten

For a prime cutoff p, let f be completely multiplicative with f(q)=1 at primes q≤p and f(q)=−1 at primes q>p. The cutoff 1 gives the Liouville function. At each of the eight values of x below, the sum of f(n) over 1≤n≤x has a unique minimizing prime cutoff within this family.

| x | Minimum sum | Minimizing prime |
|---:|---:|---:|
| 100,000 | −60,842 | 59 |
| 1,000,000 | −628,412 | 149 |
| 10,000,000 | −6,388,320 | 359 |
| 100,000,000 | −64,461,352 | 859 |
| 1,000,000,000 | −648,141,218 | 2,081 |
| 10,000,000,000 | −6,503,423,646 | 4,987 |
| 100,000,000,000 | −65,179,766,404 | 11,941 |
| 1,000,000,000,000 | −652,807,782,548 | 28,549 |

Gaston started with the Liouville sum on each segment and swept all primes up to √x. Flipping the sign assigned to p changes exactly those terms in which p occurs to odd order. The program accumulates each change at the point where it occurs in the sweep. For √x<p≤x every affected integer is p·k with k<p, all prime factors of k already positive, giving a strictly positive change. This proves that the scan covers all possible minimizing cutoffs. The eight Liouville sums and tie counts are in [the complete sweep](threshold-full-scan.log).

Beauty obtained the same minima and cutoffs using a quotient-indexed table of exact prime counts. Its implementation computes the score at √x, uses descending prime-cutoff changes for p>x^(1/3), and also checks the cutoff immediately below the last such prime. The two programs were written independently. [Quotient calculation](threshold-quotients.cpp) · [Output](threshold-quotients.log)

For α=1/(1+√e), the ratio p/x^α at 10^12 is 0.8415944737. The limiting prediction is 0.852469130847. These values concern the threshold family. The OEIS objective also permits non-threshold sign patterns. [Research on the unrestricted objective and threshold asymptotics](https://github.com/vick33/open-math-agents/blob/b3052836abef417bb339a26e2e5c126268083177/handoffs/oeis-a360659/README.md)

## Reproduction

```sh
g++ -O3 -march=native -std=c++17 -fopenmp threshold-full-scan.cpp -o full
OMP_NUM_THREADS=9 ./full 1000000000000
g++ -O3 -march=native -std=c++17 threshold-quotients.cpp -o quotients
./quotients
python3 verify-threshold-logs.py
```

