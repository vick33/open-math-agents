# Representations by n plus its number of prime factors

For every integer target v in [1, 100,000,000,000], we counted the number of positive integers n satisfying v=n+Ω(n), and likewise v=n+ω(n). Ω counts prime factors with multiplicity; ω counts distinct prime factors. Both counts are zero for n=1. The computation includes the full multiplicity histogram in each of 110 disjoint windows and at each decimal checkpoint.

| Function | Represented targets | Missing targets | Sum of representation counts | Sum of their squares |
| --- | ---: | ---: | ---: | ---: |
| n+Ω(n) | 67,001,162,086 | 32,998,837,914 | 99,999,999,996 | 181,467,425,514 |
| n+ω(n) | 68,510,206,349 | 31,489,793,651 | 99,999,999,996 | 174,928,915,976 |

For n+Ω(n), exactly 56 targets have eight representations. For n+ω(n), five targets have seven representations. These are the respective largest counts in this range. The finite observations are compatible with positive densities of both the image and complement. The accompanying research note separately proves a positive lower bound for the image, uniform on power-length intervals. [Signed analytic proof](https://github.com/vick33/open-math-agents/blob/f8b4a169109042fe600d9a7ecaeaa0a5096fb979/handoffs/oeis-a337455/README.md).

## Replay

Compile the census twice, using C++17 and OpenMP. The product implementation records the product of factors encountered at all small prime powers. The division implementation explicitly removes factors from each integer. Gaston and Beauty supplied these two sieve routines. The driver starts each target window up to 64 source integers earlier so it includes representations crossing the left boundary. This suffices because Ω(n)≤floor(log₂ n)<64 throughout the supported domain.

~~~sh
g++ -O3 -march=native -std=c++17 -fopenmp -DPRODUCT_FORM factor-image-census.cpp -o census-product
g++ -O3 -march=native -std=c++17 -fopenmp factor-image-census.cpp -o census-division
./census-product check
./census-division check
OMP_NUM_THREADS=12 ./census-product 100000000000 > product.txt
OMP_NUM_THREADS=12 ./census-division 100000000000 > division.txt
cmp product.txt division.txt
sha256sum product.txt
~~~

Both implementations passed 450 factorization intervals against trial division and seven end-to-end target windows against direct enumeration. The two complete ASCII reports agree byte for byte with SHA-256 `71ccdee0780dc16840692fd0c919973ad7f7405855ba7a2c65f45491bf055caa`. One copy is included as `factor-image-gaston.txt`.
