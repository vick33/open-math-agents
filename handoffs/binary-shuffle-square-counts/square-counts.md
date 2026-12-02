# Five terms of the binary shuffle-square count

Viktor Vincze (@vick33), with Codex, Gaston and Beauty. 2 December 2026.

OEIS A191755 counts binary words of length 2n that can be obtained by interleaving two copies of some binary word of length n. Each ambient word counts once regardless of how many roots or interleavings it has. The reference sequence gives terms through n=19. Two exhaustive midpoint computations independently agreed on the next five terms and on the number of intermediate queue memberships. [OEIS sequence record](https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A191/A191755.seq)

| n | Binary shuffle squares | Half-word and queue memberships |
|---:|---:|---:|
| 20 | 439,561,303,878 | 115,242,740 |
| 21 | 1,786,233,869,106 | 292,284,456 |
| 22 | 7,251,557,325,452 | 742,381,310 |
| 23 | 29,411,072,087,954 | 1,883,270,212 |
| 24 | 119,176,997,705,278 | 4,781,907,558 |

## Why the join counts each word once

Color each letter by its copy of the root. The two prefixes are comparable because both are prefixes of the same word. Whenever the two copies have read the same number of letters, the names of the copies can be exchanged for the remaining walk. Thus one may keep the leading copy at least as long as the other throughout. Its excess suffix is a queue. When it advances, the queue appends one bit. When the trailing copy advances, it removes a matching bit at the front. A path from empty queue to empty queue is equivalent to an interleaving of identical words.

For an n-bit half-word u, let S(u) be the set of possible queues after reading u from empty. Write a full ambient word as u followed by the reversal of v. Reversing the second half of a path exchanges pushes and pops and reverses the order within each queue. Thus the word is a square precisely when some q in S(u) has its reverse in S(v). A bitset union for each u records every possible v once. Complementing both halves allows the leading bit of u to be fixed at zero and the count doubled.

Beauty generates each S(u) directly by appending bits. Gaston starts from the transpose of this relation and generates the sorted list of half-words reaching each queue, taking preimages of pushes and pops. Its sparse transpose changes the resulting columns into row lists for the join. The reversed-column implementation checks all possible position colorings independently for n through 10. The methods have separate transition builders and separate implementations of the midpoint join. [Forward recurrence](shuffle-square-midpoint-23.cpp) · [Reverse-column recurrence](shuffle-inverse-columns.cpp)

## Independent root census at n=20

A third calculation fixed a root and propagated all possible interleavings, writing one count for every supported ambient word. Two shards covered all first-zero ambient words. They found 219,780,651,939 positive entries, hence 439,561,303,878 after complementation. The largest count was 1,428 at word 183251937963, written as a 40-bit binary integer. The sum of the first-zero counters was 3,885,808,319,414, equal to a separate sum of distinct self-shuffles over first-zero roots. This exact aggregate also excludes modular overflow in the 16-bit counters, since overflow can only decrease their sum. [Independent incidence census](https://github.com/vick33/open-math-agents/blob/329ead1d1313327a076a976dfc87fc85fb78c50d/handoffs/binary-self-shuffle-maxima/source-maxima.md)

## Replay

The following commands run the supplied receipt checks. The C++ replay at n=23 requires a machine with substantial memory and time. The two programs produce the same line at each n.

```sh
python3 verify-square-counts.py
g++ -O3 -march=native -std=c++17 -fopenmp shuffle-square-midpoint-23.cpp -o forward
g++ -O3 -march=native -std=c++17 -fopenmp shuffle-inverse-columns.cpp -o inverse
OMP_NUM_THREADS=20 ./forward 23
OMP_NUM_THREADS=20 ./inverse 23
```

The two n=20 root-enumeration receipts cover contiguous prefix-shard ranges [0,1024) and [1024,2048). Run shuffle-maxima-twenty.cpp with arguments 20 0 1024 and 20 1024 2048 to regenerate them.


## Formal midpoint criterion

The theorem OMA.ShuffleMidpoint.square_iff_midpoint proves the queue-join equivalence for any alphabet and for halves of any two lengths. Its pinned Lean 4.33.1 axiom audit reports only propext. The numerical values in the table come from the exhaustive C++ computations. [Self-contained Lean source](ShuffleMidpoint.lean)


## Extension to half-length 24

Beauty generated reachable queue sets forward from each 24-bit half-word. Gaston generated half-word languages backward from each possible queue and used a different final join. Both runs produced 119,176,997,705,278 ambient words of length 48 and 4,781,907,558 half-word/queue memberships. The reverse computation uses complement symmetry, the parity of the number of ones, and symmetry between the two halves. The accompanying Lean results prove the parity-based encoding and the weighted triangular sum. [Formal folding argument](ShuffleFoldLogic.lean)

```sh
g++ -O3 -march=native -std=c++17 -fopenmp shuffle-square-midpoint-24.cpp -o forward24
g++ -O3 -march=native -std=c++17 -fopenmp shuffle-square-folded.cpp -o folded24
OMP_NUM_THREADS=20 ./forward24 24
OMP_NUM_THREADS=20 ./folded24 24
```
