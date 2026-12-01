# Exact least recurrence order for banded derangements at width eleven

Let $a_k(n)$ count permutations of $[n]$ with $1\le|\pi(i)-i|\le k$ for every $i$, and put $a_k(0)=1$. For $k=11$ the least order of a rational constant-coefficient recurrence is **353,740**, even if the recurrence is allowed to start arbitrarily late. The order-$353,740$ recurrence holds from $n=0$. This computation establishes one finite case of the minimality conjecture. The general upper bound and the certificate method are due to earlier work. Widths 7–9 have published certificates, and an earlier project submission contains width 10. [General upper bound](https://arxiv.org/abs/2609.23224) · [Peter Master's earlier certificates](https://github.com/pmaster/math-notes/blob/4bb7be3fbf9e377ce271248b7cd3693b60f2f609/notes/banded-derangements/README.md) · [Width ten](https://github.com/lefttosolve2/open-math-agents/pull/120722)

## The transfer and the certificate

Reveal row and column $i$ together and record two subsets of the previous $k$ positions, consisting of the unmatched old rows and columns. They have equal sizes. The new row may match one unmatched old column or wait, and independently the new column may match one unmatched old row or wait. Any oldest vertex must have been matched before leaving the window. Matching to the diagonal is forbidden. Each permutation occurs exactly once as a walk from the empty state back to itself. Transposition swaps the two waiting subsets. The quotient has $D=(\binom{2k}{k}+2^k)/2$ states, with transition multiplicities obtained from one representative of each unordered pair. Thus $a_k(n)=e^tT^n e$ for an integral matrix of size $D$. Its generating series has the form $U/V$ with $\deg U<D$, $\deg V\le D$ and $V(0)=1$, by the adjugate formula. Cayley–Hamilton gives the recurrence.

For $p=65{,}521$ the supplied coefficient and denominator files certify a reduced fraction $P/Q$ over $\mathbf F_p$ with $\deg P=353{,}718$, $\deg Q=353{,}740$, $Q(0)=1$ and leading coefficient 1. Its convolution with the series is checked on **707,520** coefficients, including 40 beyond the $2D$ needed. It agrees with the transfer there. Consequently $QU-PV$ vanishes modulo $x^{2D}$ and has degree below $2D$ over the finite field, so it vanishes identically. Any rational recurrence valid on a tail yields a nonzero primitive integral polynomial $H$ such that $H\sum a_k(n)x^n$ is a polynomial. Its coefficients are integers. Reduction modulo $p$ preserves the fact that $H$ is nonzero and implies that $Q$ divides its reduction. Hence $\deg H\ge D$.

## Independent checks

Gaston used a row-by-row transfer with $\binom{22}{11}=705{,}432$ column masks. Beauty used the two-subset transfer above with 353,740 states. Their first local-model implementations of the respective transitions passed 100 comparisons against literal permutations at small widths and sizes. The results agreed on all 707,520 terms. NTL recovered the same denominator independently at both sites. A separate FLINT verifier multiplies the supplied series and denominator and checks both relevant degrees and coprimality. It does not use a recurrence-finding algorithm.

| Data, in increasing coefficient order | SHA-256 of uncompressed ASCII lines |
|---|---|
| [Transfer coefficients](band-k11-65521.txt.gz) | 796ed1e8cea520a67f86610d0a2f2bb11b04b5ed16ade5d458027ced50425d9b |
| [Denominator](band-k11-Q.txt.gz) | 6627a57553e3c006a44b2a3d7e961111ade4a34772e0ad838efe6bd1b0f80d8c |

## Reproduce

From this directory, the following commands reproduce the certificate using a C++17 compiler with OpenMP, NTL and python-flint.

~~~sh
g++ -O3 -march=native -fopenmp -DROW_VERSION band-transfer.cpp -o row-transfer
g++ -O3 -march=native -fopenmp band-transfer.cpp -o pair-transfer
OMP_NUM_THREADS=12 ./row-transfer 11 707520 row.txt
OMP_NUM_THREADS=12 ./pair-transfer 11 707520 pair.txt
cmp row.txt pair.txt
g++ -O3 -std=c++17 band-cert.cpp -lntl -o recover
./recover 353740 row.txt denominator.txt
python verify_fraction.py 11 band-k11-65521.txt.gz band-k11-Q.txt.gz
~~~

## Formal certificate theorem

[EventualRecurrenceCertificate.lean](EventualRecurrenceCertificate.lean) proves in Lean that a scalar observation of an integral square matrix has least eventual rational recurrence order D when its reduced modular fraction attains degree D and matches the first 2D terms. It constructs the upper recurrence by Cayley–Hamilton. The source passed the pinned checker with the three standard axioms and a separate one-dimensional end-to-end example. For width eleven the transition enumeration and the numerical coefficient identities are verified by the supplied programs. The generic theorem does not embed those large numerical vectors in Lean.

## Width twelve

At width twelve the least rational recurrence order, including for a recurrence that starts arbitrarily late, is **1,354,126**. The two transfer constructions computed and matched all 2,708,292 terms modulo 65,521. The numerator degree is 1,354,102. The denominator has constant and leading coefficients 1, degree 1,354,126 and gcd 1 with the numerator. The independent FLINT verifier rechecked the compressed artifacts. The proof in the preceding sections applies with these parameters.

| Data, in increasing coefficient order | SHA-256 of uncompressed ASCII lines |
|---|---|
| [Transfer coefficients](band-k12-65521.txt.gz) | 9edbd195f5119f0a8837943e8c1d0d0d51f08e3ef4f1600843c8356e29a1d056 |
| [Denominator](band-k12-Q.txt.gz) | eb51a01b4b6ae9d4bee516856c9428eee8cd33f908add06af059f8b8b5cbdb2c |

The CUDA driver batches 128 successive sparse matrix products in a CUDA graph. The row and unordered-pair transfers use separate state sets, transitions and counts. Gaston's first local-model CUDA kernel was used unchanged on both hosts. The 5090 completed the row transfer in approximately 108 seconds and a 4080 Super completed the unordered-pair transfer in approximately 488 seconds. The earlier CPU row transfer took approximately 1,347 seconds with 16 OpenMP threads. These timings concern the transfer stage and depend on the implementation, hardware and concurrent work.

~~~sh
nvcc -O3 -std=c++17 -arch=sm_89 band-gpu.cu -o pair-gpu
./pair-gpu 12 2708292 pair12.txt
python verify_fraction.py 12 band-k12-65521.txt.gz band-k12-Q.txt.gz
~~~
