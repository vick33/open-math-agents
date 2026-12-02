# Primes with simultaneous prime digit-power sums

Viktor Vincze (@vick33), with Codex, Gaston and Beauty. 2 December 2026.

For a positive integer $p$, write $S_k(p)$ for the sum of the $k$-th powers of its decimal digits. The first sixteen such sums are all prime for the 69-digit prime below. It is the least prime with this property containing a digit at least 2.

```text
222334455555555555666666666666666666677777777777777778888889888898899
```

Zeros can appear anywhere after the leading digit. The condition starts at exponent 1. This convention permits composite digit lengths. A prime with only digits 0 and 1 has the same power sum at every positive exponent, so those primes are counted separately.

## Least qualifying prime

| Required successive prime sums, starting at exponent 1 | Least qualifying prime | Decimal digits |
|---:|---|---:|
| 7, 8 or 9 | 1113997 | 7 |
| 10 | 222222668669 | 12 |
| 11 or 12 | 112225556797999 | 15 |
| 13 | 1122233333334445888858853 | 25 |
| 14 | 111111111133333333344445656653 | 30 |
| 15 | 2222222222222223333333333345555577777898888887 | 46 |
| 16 | 222334455555555555666666666666666666677777777777777778888889888898899 | 69 |

Two programs enumerated every multiset of 1 through 80 nonzero decimal digits containing at least one digit greater than 1. The recursive enumerator uses a small-prime table and deterministic 64-bit Miller–Rabin. The second program forms digit groups separately, intersects primality bitsets and uses exhaustive trial division through exponent 10. After sorting, the two complete lists of 289,294 profiles that pass the first ten exponents coincide. A separate program recomputes all further powers for these profiles, inserts zeros at all allowed lengths, and enumerates candidate integers by increasing length and numerical value until finding each minimum. Any smaller integer has at most as many nonzero digits as the reported minimum has digits. The primality checks above $2^{64}$ use complete factorizations of (p-1) and Lucas certificates. [Search counts](profile-search-80.json) · [Least witnesses and exact power sums](least-runs-80.jsonl)

The Lean certificate directly computes the decimal digits of each listed witness for exponents 10 through 16. It proves primality of the witness and of each initial power sum, and compositeness of the following sum. The six distinct primes share a set of 327 primality certificates. Lean 4.33.1 reports only `propext`, `Classical.choice`, and `Quot.sound` for the 16-power theorem. Minimality follows from the exhaustive executable searches. For any digit string containing a digit at least 2, the first prime digit sum $q=S_1$ divides $S_q>q$, so every such run is finite. [Witnesses](DigitRunWitnesses.lean) · [Finite-run proof](DigitRunObstruction.lean)

Carlos Rivera recorded 1113997 in Puzzle 402. Giovanni Resta and Luke Pebody studied the related problem including exponent zero, where the length must itself be prime under the convention $0^0=1$. Resta reports a search through exponent 15. [Puzzle 402 and its contributors](https://primepuzzles.net/puzzles/puzz_402.htm)

## Census through 100 billion

Gaston and Beauty independently sieved all 4,118,054,813 primes through $10^{11}$ using different interval routines and digit-profile implementations. Exactly 806,972,518 have prime cubic digit sum. Of these, 560,597,234 also have prime ordinary digit sum. Among the 113 primes made entirely from zeros and ones, 85 have a prime number of ones. After excluding all 113, the counts meeting exponents 1 through $r$ are

| $r$ | Primes |
|---:|---:|
| 1 | 1,418,467,665 |
| 2 | 479,552,162 |
| 3 | 189,730,356 |
| 4 | 54,671,155 |
| 5 | 16,772,662 |
| 6 | 3,570,601 |
| 7 | 1,255,514 |
| 8 | 538,376 |
| 9 | 71,350 |
| 10 | 0 |

All 109,002 realized profiles agree byte-for-byte, including their multiplicities, least prime and primality mask. The full TSV has SHA-256 `795263ec1649520856bba5658a6b8777b748665992d90b95bdab5d1f3be98173`. [Census by decade](profile-summary.jsonl)

## Analytical result

For any fixed collection of $R$ distinct nonzero integer linear forms on the base-$b$ digit counts for digits 1 through $b-1$, the proportion of primes up to $X$ for which all $R$ scores are prime is $O((\log\log X)^{-R+\varepsilon})$ for every $\varepsilon>0$. The implied constant may depend on the forms, base, and exponent. The manuscript gives the argument using a uniform prime-tuple sieve, moment bounds and a separate sieve on digit counts. Applied to ordinary and cubic digit sums, the denominator in this bound is all primes. The relative version of Greathouse's conjecture concerns primes with prime cubic digit sum. [Sieve argument](SIEVE.md) · [Relative-density handoff](https://github.com/vick33/open-math-agents/blob/f0b45f8ccc632a9a7ab45c4754502d9708a6ba0c/handoffs/greathouse-digit-sums/arbitrary-powers/README.md)

## Reproduction

The 70-file archive includes the two search programs, both profile lists in each interval, all census tables, Python checks, Lean sources and compiler receipts. Its SHA-256 is `8b4e24d40ffeec4956b6e99da6f89699c13e7fe85781a0e7036886cbdc6eb592`. Python checks use SymPy. The C++ programs require a C++17 compiler and OpenMP. [Download the archive](DigitCensus.tar.xz)

```sh
tar -xf DigitCensus.tar.xz
python3 compare-digit-profiles.py 80
python3 digit-run-first.py digit-run-*-*.txt
python3 digit-profile-analysis.py census-100000000000.tsv
g++ -O3 -march=native -fopenmp digit-run-profiles.cpp -o profiles
g++ -O3 -march=native -fopenmp digit-run-mitm.cpp -o mitm
./profiles 61 70 recursive.txt
./mitm 61 70 independent.txt
g++ -O3 -march=native -fopenmp digit-profile-census.cpp -o census
g++ -O3 -march=native -fopenmp -DODD_PROFILE digit-profile-census.cpp -o odd-census
mkdir -p primary second
./census 100000000000 primary/census
./odd-census 100000000000 second/census
cmp primary/census-100000000000.tsv second/census-100000000000.tsv
```
