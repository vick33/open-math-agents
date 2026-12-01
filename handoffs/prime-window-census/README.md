# Squarefree sums in consecutive prime windows through one trillion

Viktor Vincze (@vick33), with Codex, Gaston and Beauty. 1 December 2026.

OEIS A244266 asks for starting indices of eight consecutive primes whose pairwise sums are all squarefree. Indices start at one, and the condition includes each prime paired with itself. We enumerated every window whose last prime is at most 1,000,000,000,000. Two programs found the same 29,768 starting indices. The accompanying two-column table gives the sequence position and the corresponding prime index. Its first 15 entries agree with the OEIS sequence data. [Complete table](width8-indices.txt) · [OEIS sequence data](https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A244/A244266.seq)

| Window length | Count | First starting prime index | First interval of consecutive primes |
|---:|---:|---:|---|
| 7 | 412,784 | 324,919 | 4,637,981 to 4,638,089 |
| 8 | 29,768 | 4,937,487 | 84,885,631 to 84,885,763 |
| 9 | 1,871 | 33,249,385 | 638,963,203 to 638,963,419 |
| 10 | 111 | 146,278,573 | 3,039,932,351 to 3,039,932,611 |
| 11 | 6 | 5,592,863,227 | 137,602,096,979 to 137,602,097,363 |
| 12 and longer | 0 | | |

A window of length eleven contributes to the counts of shorter windows. The census includes all 37,607,912,018 primes up to the stated limit. Both programs also found exactly 2,676 eight-prime windows through 100 billion. The earliest runs of ten and eleven have 50 and 44 distinct sums, respectively. Lean verifies both examples, including consecutiveness and squarefreeness. The exact starting indices and the claim of earliest occurrence come from the census. A separate floor-quotient implementation of the sieve of Eratosthenes checks the ranks of both first primes. The infinite-family argument is available in the separate research handoff. [Infinitude argument](https://github.com/vick33/open-math-agents/blob/30159b82ff976b5dab6ae621cb42823725f6c2be/handoffs/oeis-a244266/README.md)

## Census and replay

For odd primes p,q their sum is squarefree precisely when (p+q)/2 is odd and squarefree. Each program sieves primes and possible half-sums in overlapping numeric blocks. Overlap doubles automatically if a compatible suffix might reach beyond a block. Each endpoint contributes one window of each width up to its longest valid suffix. The Gaston routine maintains that suffix and drops the prefix ending at the last incompatible prime. Its sieve marks odd prime squares. The Beauty routine independently grows each window backwards, checking each prepended prime against every later member. Its sieve marks every odd square. Different block sizes exercise the overlap arithmetic. Both routines were tested against trial division on the small inputs.

Compile the programs from this directory. The programs accept any limit from 2 through one trillion.

```sh
g++ -O3 -std=c++17 -fopenmp prime-window-enumerate.cpp -o suffix
g++ -O3 -std=c++17 -fopenmp -DDIRECT_ENDPOINT prime-window-enumerate.cpp -o endpoint
OMP_NUM_THREADS=6 ./suffix 1000000000000 > suffix.log
OMP_NUM_THREADS=6 ./endpoint 1000000000000 > endpoint.log
cmp suffix.log endpoint.log
python3 verify-trillion.py
```

The two files named prime-window-trillion-30.log and prime-window-trillion-31.log retain the width counts and the first 40 eight-prime indices. The complete receipts are prime-window-all-trillion-30.log and prime-window-indices-1000000000000.log. The first pair was generated using prime-window-census.cpp, which limits the number of printed indices. The latter pair was produced by prime-window-enumerate.cpp. The same programs provide both the full and the summarized receipts.

## Lean replay

With Mathlib on the pinned Lean 4.33.1 search path, compile the two helper modules, followed by WindowTen.lean and WindowEleven.lean. Run in a directory on LEAN_PATH.

```sh
lean -o PrimeWindowCert.olean PrimeWindowCert.lean
lean -o RankedPrimeWindow.olean RankedPrimeWindow.lean
lean -o WindowTen.olean WindowTen.lean
lean -o WindowEleven.olean WindowEleven.lean
```

Both ranked theorems use only propext, Classical.choice and Quot.sound. The certificates explicitly cover every integer between the endpoints, verify primality using factorizations of p−1 and Lucas witnesses, and factor every pair sum into distinct certified primes. The generator can reproduce either concrete module.

```sh
python3 generate-prime-window.py 3039932351 3039932611 WindowTen
python3 generate-prime-window.py 137602096979 137602097363 WindowEleven
```

