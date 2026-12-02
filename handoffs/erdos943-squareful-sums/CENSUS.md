# Powerful pairs through one trillion

Two independent full scans agree for every tile from 0 to 1,000,000,000,000 inclusive. They count ordered pairs a+b=n with a,b powerful and allow zero, as in the Lean catalogue. The maximum is **880**, first attained at **781,861,380,300**. One Lean certificate checks 880 distinct representations directly. [Full histogram](census1t-dual.json) · [Kernel witness](SquarefulAt781861380300.lean)

| Statistic | Exact value |
|---|---:|
| Inputs, including zero | 1,000,000,000,001 |
| Inputs with at least one representation | 550,346,412,102 |
| Total ordered representations | 3,655,261,294,076 |
| Sum of squared representation counts | 51,364,653,842,324 |

The GPU lists powerful numbers uniquely as x²y³ with squarefree y and counts unordered summands with their multiplicities. The CPU independently lists products of prime powers of exponent at least two, then counts ordered pairs. In each of 100,001 tiles the implementations agree on the entire histogram, maximum, first maximizing index and 64-bit rolling hash of the sequence of counts. The SHA-256 digest of the ordered line-digest list is 72d0c9e1ddbc522be4d6cc3b095f05da322e7b0bc5f0f9359eb53b37a94d4661. This is a computational exhaustion of the range. The explicit positive lower bound at the maximizing index also has a kernel certificate. [Both enumerators](squareful-convolution.cu) · [CPU source](squareful-cpu.cpp) · [Audit script](verify-trillion.py)

A further GPU scan counts positive pairs with gcd exactly 1 through 100 billion. Their total is **152,089,152,405**. The largest count is **256** at 74,284,052,601. A separate Möbius-inversion computation gives the identical total. It also gives counts for 22 gcd classes at every decade from 1,000 through one trillion. [Primitive histogram](primitive100b.json) · [Möbius data](primitive-mean.log) · [Limiting gcd law](GCD-DISTRIBUTION.md)

Extract the raw logs into the same directory as the verification scripts. Run python3 verify-trillion.py dual and python3 verify-primitive-tiles.py. Both scripts check complete coverage, overlap boundaries, per-tile cardinalities, and reported extrema. The first compares two full digests and histograms per tile. The second matches the aggregate to the separately computed Möbius total. [All raw tiles](SquarefulCensus.tar.xz) · [Primitive audit](verify-primitive-tiles.py) · [Exact decomposition](PRIMITIVE.md) · [Formal equivalence](EQUIVALENCE.md)
