# Exact least recurrence order for banded derangements of width fourteen

For permutations $\pi$ of $\{1,\ldots,n\}$ with $1\le|\pi(i)-i|\le14$ at every position, let $a(n)$ count all such permutations, including $a(0)=1$. The least order of a homogeneous rational constant-coefficient recurrence for $a(n)$ is **20,066,492**. It remains the least order if the recurrence is only required to hold eventually.

The usual transposition quotient of the integral matching transfer has $D=(\binom{28}{14}+2^{14})/2=20,066,492$ states. Its scalar generating function has an integral representation $U/V$ with $\deg U<D$, $\deg V\le D$ and $V(0)=1$. Cayley–Hamilton gives a recurrence of order at most $D$. This upper bound and the finite-field certificate method build on published work. [Alekseyev and Khomovsky, Theorem 5.2](https://arxiv.org/abs/2609.23224) · [Peter Master's earlier certificates](https://github.com/pmaster/math-notes/blob/4bb7be3fbf9e377ce271248b7cd3693b60f2f609/notes/banded-derangements/README.md) · [Width thirteen](https://github.com/vick33/open-math-agents/blob/9d63c7dfa396e18e1880820789c3b262929b0d46/handoffs/banded-derangements-thirteen/WIDTH13.md)

## Coefficients and denominator

Gaston generated 40,133,120 consecutive coefficients modulo 65,521 using 40,116,600 states and 310,532,200 directed transitions. Beauty's unordered-pair transfer independently agreed through 1,048,576 coefficients. A second full vector assembled from direct blocks and time-reversed matrix products on Beauty agreed with Gaston's direct vector. The projections used checkpoint states from Gaston's direct run. The two full-vector SHA-256 values agree. The independent prefix transfer used 20,066,492 quotient states and 384,015,090 transitions with multiplicity.

Gaston reconstructed the fraction using NTL minimal-polynomial recovery with a larger FFT root cap. Beauty independently recovered it by FLINT half-GCD applied to $x^{2D}$ and the truncated series. Both programs multiplied the candidate denominator by all $2D+136$ input coefficients and checked coprimality. Each returned numerator degree **20,066,464** and denominator degree **20,066,492**, with constant and leading denominator coefficients both 1 and gcd equal to 1. The two denominator files have the same digest. [NTL receipt](band-width14-ntl-certified.log) · [FLINT receipt](band-width14-flint.log)

| Vector | Terms | SHA-256 of uncompressed ASCII, one decimal residue and LF per line |
|---|---:|---|
| Transfer series | 40,133,120 | 720daaaaeb0683bd46528ad6b058b0057fb89c58d35ee44d78bc1935d7284256 |
| Reduced denominator | 20,066,493 | e03b9a444ec3718a951118cfbafc79c1886140313c1d8e0e32d3b86267450cbd |

In the finite field the checked fraction $P/Q$ agrees with $U/V$ on at least $2D$ initial coefficients. Thus $QU-PV$ vanishes modulo $x^{2D}$ and has degree less than $2D$, so it vanishes identically. An eventual rational recurrence of order $r$ would give a primitive integer polynomial $H$ of degree at most $r$ for which $H\sum a(n)x^n$ is a polynomial with integer coefficients. Reducing modulo 65,521 leaves $H$ nonzero and forces $Q$ to divide it. Hence $r\ge D$. The same lower bound applies over $\mathbf C$ because consistency of the rational linear equations for normalized recurrence coefficients descends to $\mathbf Q$.

The difference $28$ between the denominator and numerator degrees also follows from a general reciprocal-functional-equation argument. A separate generic minimality theorem concerns independent band weights. [Reciprocity at every width](RECIPROCITY.md) · [Generic recurrence orders](GENERIC.md)

## Replay

The files ending in .u16 contain little-endian unsigned 16-bit integers. Each holds up to 4,194,304 coefficients. The manifest lists their order and hashes. The unpacker verifies each chunk, both full-vector digests, and the total lengths. It can verify the chunks without writing the ASCII files. [Manifest](k14-manifest.json) · [Unpacker](pack-band14.py)

~~~sh
python3 pack-band14.py unpack .
python3 verify_fraction.py 14 k14-series.txt k14-denominator.txt
g++ -O3 -std=c++17 band-half-gcd.cpp -lflint -o half-gcd
./half-gcd 20066492 k14-series.txt recovered.txt
cmp k14-denominator.txt recovered.txt
~~~

To regenerate the direct transfer, build the ordered CUDA implementation for the installed GPU and run with a fresh output name. The checkpointed driver writes its restart state beside the text file. The FLINT check above accepts the regenerated series directly.

~~~sh
nvcc -O3 -std=c++17 -DROW_VERSION band-gpu-checkpoint.cu -o rows
./rows 14 40133120 regenerated.txt
cmp regenerated.txt k14-series.txt
~~~

The ordinary NTL 11.5.1 build caps its FFT root exponent at 25. For the independent NTL replay we rebuilt a private copy with NTL_FFTMaxRoot set to 28 in include/NTL/FFT.h, including its preprocessor bound comparison, and compared the width-ten denominator with the existing reference before using the larger build. The FLINT procedure uses its standard library. The included Lean file proves the general certificate implication. The numerical arrays were verified by the independent compiled programs. [Lean implication](EventualRecurrenceCertificate.lean)
