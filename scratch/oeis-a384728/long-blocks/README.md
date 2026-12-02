# A faster conventional growth bound for the A384728 root-count ratio

The maximum binary shuffle-square root count M(n) grows exponentially faster than the catalogue prefix count a(n). For positive n≥16 we obtain

\[
M(n)>2^{\lfloor (n-116000)_+/35\rfloor} a(n),\qquad
\liminf_{n\to\infty}(M(n)/a(n))^{1/n}\ge1.020284378683\ldots .
\]

The previous fully kernel-checked inequalities have a smaller onset, with a factor of two per 59 root letters from offset 153 and a per-letter factor 1.01185 from offset 154. [Unconditional Lean proof and conventional exposition](https://github.com/vick33/open-math-agents/blob/2d3ee180493d5c5125e6e63c3bc1e26b65319092/scratch/oeis-a384728/classification/PROOF-AND-GROWTH.md)

## Finite witness and proof

Restrict the pending queue to length 22 when interleaving a root with itself to form the ordinary alternating word. After an input prefix of the root, retain the set of all possible pending queues. Read a letter b by appending it wherever the next alternating ambient letter equals b, then closing under every legal matching pop. Accept if the final set contains the empty queue. The reachable nonempty subsets give a deterministic graph with 4,749,455 states. Each accepting input is a distinct root of a single literal alternating ambient word.

Two C++ implementations computed the exact accepted counts for root lengths 738, 1,476 and 4,428. One stores explicit sorted queue subsets. The other stores a suffix word and the mask of possible suffix lengths, using the fact that every pending queue is a suffix of the root prefix just emitted. Each ran on a different server using GMP integers and both reproduced all three counts. For length 4,428 the integer W has 991 decimal digits. The SHA256 of those decimal digits is a5d49de62c14dccc37ff694a42c7c24f55124486d1c632ea5be2efbd6875fc05. The full integer is in block4428.txt and independently in compact4428.txt.

Concatenate copies of the alternating witness and pad any leftover root length with zeros. Choices of roots for its blocks remain distinct because the split positions are fixed. Thus M(n) is at least W to the power floor(n/4428). The verified prefix transfer bound gives a(n)≤1023^ceil(n/14), so the asymptotic ratio base is bounded below by W^(1/4428)/1023^(1/14). Here W^(1/4428)=1.6738338795225….

For the explicit uniform inequality, put k=floor(n/4428), u=ceil(n/14) and z=floor((n−116000)/35) for n≥116000. Integer division gives 35z+111001≤4428k and 35u≤11070k+11100. The exact numerical checks W^35≥2^4428·1023^11070 and 1023^11100<2^111001 imply (2^z·1023^u)^35<W^(35k). The earlier complete classification supplies M(n)>a(n) at all smaller n≥16. The same argument for the 738-letter block gives a 49-letter doubling rate after offset 27000.

ShuffleLongBlock35.lean and ShuffleBlockRate49.lean kernel-check the arithmetic and concatenation with the single hypothesis that the displayed block has at least the supplied number of distinct roots. The corresponding finite block counts are conventional exact computations reproduced by the two independent implementations. The catalogue classification and the 59-letter theorem in the linked archive are unconditional Lean results.

## Reproduction

First run python3 verify.py to compare both stored outputs and verify the integer inequalities. With C++17, OpenMP and GMP development headers installed:

~~~sh
g++ -O3 -std=c++17 -fopenmp shuffle-growth-block.cpp -lgmpxx -lgmp -o explicit-block
g++ -O3 -std=c++17 -fopenmp compact-exact-block.cpp -lgmpxx -lgmp -o compact-block
OMP_NUM_THREADS=16 ./explicit-block 22 4428 1670
OMP_NUM_THREADS=16 ./compact-block 22 4428
~~~

Both implementations use the same elementary integer path recurrence. The compact implementation retains the earlier local-model helpers, Gaston's Qwen3.8-27B-UD-Q5_K_XL transition routine and Beauty's Qwen3.6-35B-A3B-UD-Q4_K_M certificate validator. Its four small graph/count checks run before the length-4,428 calculation. The explicit-queue implementation is independent of these two helpers. For the Lean algebra, put the previously published classification-and-growth modules on LEAN_PATH, then compile each new Lean file with the same pinned 4.33.1 toolchain.

## Additional finite maximum

The exterior search in outside-global.py examined every word of ambient length 40, using complementation to fix its first letter to zero and the proved prefix-and-suffix feasibility bound to discard branches. Its exact global maximum for n=20 is 1,428, compared with a(20)=1,016. There is one maximizing word beginning in zero. Run python3 outside-global.py 20 1427 20 to reproduce newmax20.log. Together with the preceding archive, the conventional maxima at n=16,17,18,19,20 are 231,333,572,848,1428. The global upper bounds for these five lengths are conventional computations. Their attaining root counts and every global maximum through n=15 are kernel-checked in the preceding archive.
