# Minimum recurrence order for banded derangements of width thirteen

Let a(n) count permutations π of {1,…,n} with 1 ≤ |π(i)−i| ≤ 13 at every index, and set a(0)=1. The least order of a constant-coefficient recurrence over the rationals, even one that only holds eventually, is **5,204,396**.

Gaston enumerated ordered transfer states and Beauty independently identified states under transposition. The ordered computation used 10,400,600 states and 75,300,344 transitions. The transposition quotient used 5,204,396 states and 88,549,820 transitions, including multiplicities. Both produced exactly the same 10,408,832 coefficients modulo 65,521. Both recovered the same denominator with NTL. The numerator degree is 5,204,370. The denominator degree is 5,204,396, its leading and constant coefficients are 1, and its gcd with the numerator is 1.

| Uncompressed file in increasing coefficient order | SHA-256 |
|---|---|
| [Transfer series](band-k13-65521.txt.gz) | cae833eefd6b9771f3f1ee6eaedf4dbf890b4ac32dd408547619d73090353c8d |
| [Denominator](band-k13-Q.txt.gz) | 880d2ac5ec9eec9ed4e2a15fc1bbb2e6d87d7f7f54aad6ac13ebf22e70fc2d1c |

The quotient transfer has D=(binom(26,13)+2¹³)/2 states. Its integral matrix gives a generating function U/V with deg U<D, deg V≤D and V(0)=1. The certificate checks the first 2D+40 coefficients. Reduction modulo 65,521 shows that QU−PV vanishes to that order and has degree less than 2D, so it vanishes identically. Any eventual rational recurrence can be scaled to a primitive integral polynomial H such that H·a is a polynomial in the generating-function variable. After reduction, H remains nonzero and the reduced denominator Q must divide it. Thus deg H≥D. Cayley–Hamilton gives the matching upper bound. [General bound and predecessor computations](https://github.com/vick33/open-math-agents/tree/ef01ec26b90af6eea77299394c6b69882f628da0/handoffs/banded-derangements-twelve)

## Reproduction

The following check uses python-flint and the two supplied compressed vectors. It directly multiplies the denominator against the transfer series, checks the degrees, and computes the gcd.

```sh
python3 verify_fraction.py 13 band-k13-65521.txt.gz band-k13-Q.txt.gz
```

The two CUDA builds below independently reproduce the transfer inputs from the two included state generators. Each argument specifies the band width and the number of terms. The final commands recover the denominator using NTL.

```sh
nvcc -O3 -std=c++17 -DROW_VERSION band-gpu.cu -o rows
nvcc -O3 -std=c++17 band-gpu.cu -o pairs
./rows 13 10408832 rows.txt
./pairs 13 10408832 pairs.txt
cmp rows.txt pairs.txt
g++ -O3 band-cert.cpp -lntl -lgmp -o certificate
./certificate 5204396 rows.txt denominator.txt
```

The supplied Lean file proves the general eventual-recurrence certificate implication. The vectors and the independent programs supply its finite arithmetic evidence for width thirteen.

