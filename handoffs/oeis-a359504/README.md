# A359504 and the least missing prime

The reduction at [commit 7144c167](https://github.com/vick33/open-math-agents/blob/7144c167d9b4cbe86e66172daed2c9db9564d898/reductions/oeis-a359504.R2.lean) passed the Left to Solve kernel checker using only `propext`, `Classical.choice`, and `Quot.sound`.

Suppose q is the least prime absent from a prefix. A squarefree product u of primes less than q, with q dividing u+1, can be formed from that prefix. If u<q², the first admissible product is at most u, so its successor has at most one distinct new prime divisor. Two distinct new divisors would have product strictly above q². For q=5, use 6 if 7 has yet to appear and use 14 otherwise. The other primes below 11 have witnesses 1, 2, and 6.

The checker establishes a uniform bound on the time needed to see the primes up to x. Suppose suitable representatives for all prime moduli from 11 through x have size at most B, where B≥14. Until that prefix includes every prime through x, each step inserts a fresh prime at most B+1. Consequently every prime through x appears within B+2 terms. This argument uses no assumption about uniqueness of the new divisor.

Booker and Pomerance provide squarefree p-smooth representatives for all moduli p≥11 in Theorem 1 of [Squarefree smooth numbers and Euclidean prime generators](https://arxiv.org/abs/1607.01557). The nonzero residue −1 excludes p itself as a factor. Munsch and Shparlinski bound the maximum size needed by p^(3/2+o(1)) as p tends to infinity in Theorem 1.4 of [On smooth square-free numbers in arithmetic progressions](https://arxiv.org/abs/1710.04705). Thus all sufficiently large least missing primes have a witness below p². Moreover, for every ε>0 all primes up to sufficiently large x occur by x^(3/2+ε)+2. One takes a uniform upper bound for the finitely many moduli below the asymptotic threshold.

These two published inputs imply that only finitely many actual indices can violate Brennan's conjecture. The Lean file states them as hypotheses and proves the finite-exception implication. The resulting cutoff is unspecified. The conjecture at all indices remains open.

## Finite calculation

The accompanying [C program](verify-a359504.c) enumerates all 5,761,451 prime moduli from 11 through 100,000,000. For each q it tests successive k<q until kq−1 is squarefree with largest prime factor less than q. All moduli succeed by k=22. At q=8,861 the first success is k=22. The Lean kernel checked that modulus separately. Kernel-checked CRT and Dirichlet arguments also show that for every fixed L there are arbitrarily large prime moduli q for which *every* squarefree representative of −1 exceeds Lq.

```sh
cc -O3 -std=c11 verify-a359504.c -o verify-a359504
./verify-a359504
```

The squarefree test removes each trial prime once, rejecting a second occurrence. The remaining factor is 1 or prime. The program checks it is less than q. All smaller extracted factors are less than q because k<q. The [complete output](output.txt) includes the multiplier histogram and a sum of the least multipliers. This independent C calculation does not supply an upper bound on the analytic cutoff.
