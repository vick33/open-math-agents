# A periodic binary shuffle square eventually loses at every length

Viktor Vincze (@vick33), with Codex research and independent computations on Gaston and Beauty. 1 December 2026.

Let $a(n)$ count the distinct binary words $u$ whose two copies can be interleaved to form the length-$2n$ prefix of $00110011\ldots$. Let $M(n)$ be the largest number of distinct roots of any binary word of length $2n$. Bartłomiej Pawlik conjectured in OEIS A384728 that $a(n)=M(n)$ for infinitely many $n$. We prove the contrary. The exact equality set is **$\{1,2,\ldots,13,15\}$**. A short pair of certificates first shows that $a(n)<M(n)$ for every $n\ge26568$; a second computation resolves all remaining lengths. Both the upper and lower certificates count distinct words. [OEIS A384728](https://oeis.org/A384728), [Datko and Pawlik, *Roots of Binary Shuffle Squares*](https://doi.org/10.3390/sym17020305)

## The pending queue

For a fixed shuffle realization, write $i,j$ for the lengths consumed from its two identical copies. We may assume $i\ge j$ at every step: at equality, give the next input letter to a copy called the leader and interchange the two names whenever necessary. The pending queue is the contiguous root substring from position $j$ through position $i-1$, oldest letter first. Emitting a new root letter appends it to this queue; consuming a letter of the trailing copy removes a matching head. The ambient time is $i+j=2i-d$ where $d=i-j$ is the queue length.

## Upper bound for the periodic prefix

Cut the ambient word into blocks of length $L=2m$, with $m=12$ or $14$. Both block lengths are multiples of four, so every block begins in the same phase. For a block, list every **distinct ordered** pair $(x,y)$ of words obtainable by assigning each ambient position to one of two tracks in its original order. Put $j=|x|$ and $l=L-j=|y|$. For each of the $m$ equal-letter runs we need only decide whether the first track consumes zero, one or two of the letters. Keeping the two resulting strings in a set removes all duplicates.

Fix the incoming gap $d$. The outgoing gap is $d'=d+j-l$; discard negative endpoints. A block realizing $(x,y)$ means the leader emits $x$ and the trailing copy consumes $y$. At interior positions we allow either copy to be ahead. This can only enlarge the upper bound. Let the nonnegative matrix $A_{d,j}$ have columns indexed by incoming queues and rows indexed by outgoing queues. Each entry counts the possible **distinct emitted block words** at that transition. It can be represented as follows.

* If $d\ge l$, the incoming queue must be $yz$ and the outgoing queue is $zx$. For each fixed untouched middle word $z$, the operator is the same zero-one matrix $B_{x,y}=\mathbf1_{(x,y)\text{ in the list}}$. Reordering rows and columns exhibits a direct sum of copies of $B$. Its Euclidean operator norm is exactly that of $B$.
* If $d<l$, the overlap length is $o=l-d$. An incoming queue $q$ and an outgoing queue $q'$ match a listed pair precisely when $y=qv$ and $x=vq'$ for some $o$-letter word $v$. Define $B_{q',q}$ to count these distinct $v$. Now $A_{d,j}=B$. Different overlap words supply different emitted words.

Let $V_d$ be the vector of macro-path counts indexed by length-$d$ queues, starting from the empty queue with count one. A path records one emitted word per block. For every root, any realizing ordinary shuffle gives such a path ending with empty queue. A path's emitted words reconstruct its entire root, so the number of roots is at most the number of paths. Different paths can reconstruct the same root without affecting this upper bound. By the triangle inequality and the operator bounds above, one block increases $\sum_d\|V_d\|_2$ by a factor at most
$$C_m=\sup_{d\text{ even}}\sum_{j:d+j-l\ge0}\|A_{d,j}\|_2.$$
Only even gaps are reachable from zero. For $d\ge L$, all terms are the disjoint case and are independent of $d$, so it suffices to check $d=0,2,\ldots,L$. The empty-to-empty count is bounded by the final sum of norms. Finally $a(n)\le a(n+1)$: append the next equal pair of ambient letters and give one to each copy. This proves $a(n)\le C_m^{\lceil n/m\rceil}$, including all incomplete final block lengths.

**Exact integer norm certificate.** Delete zero rows and columns. For a nonnegative block matrix $B$ write $H=B^\mathsf TB$ and $u=H^s\mathbf1$, with $s=32$ for $m=12$ and $s=24$ for $m=14$. All components of $u$ are positive, since every retained column gives a positive diagonal entry in $H$. Compute the least integer $b$ with $10000^2Hu\le b^2u$ componentwise. Then $\|B\|_2\le b/10000$. For an elementary proof, weighted Cauchy–Schwarz bounds the square of the $r$th component of $Bx$ by
$$(\sum_c B_{r,c}u_c)(\sum_c B_{r,c}x_c^2/u_c).$$
Summing over $r$ and using the componentwise inequality proves the claim. The zero matrix has bound zero.

The complete row sums, in units of $1/10000$, are below. The Python program enumerates at most $3^m$ run assignments. The independent C++ program enumerates every one of the $2^{2m}$ positional partitions before deduplication and uses its own exact-integer arithmetic. Both programs returned every entry in this table.

| $d$ | 24 letters | 28 letters |
| ---: | ---: | ---: |
| 0 | 2736925 | 6338485 |
| 2 | 3409544 | 7922546 |
| 4 | 3253808 | 7556836 |
| 6 | 3433908 | 7870278 |
| 8 | 3488973 | 7884543 |
| 10 | 3656992 | 8167865 |
| 12 | 3840995 | 8476205 |
| 14 | 4046005 | 8880343 |
| 16 | 4228799 | 9294065 |
| 18 | 4339307 | 9660785 |
| 20 | 4415319 | 9941021 |
| 22 | 4443941 | 10089558 |
| 24 | 4453941 | 10181056 |
| 26 | 4453941 | 10211491 |
| $\ge28$ even | 4453941 | 10221491 |

There are exactly 405592 and 3414203 distinct full pairs, respectively. In particular
$$a(n)\le 1023^{\lceil n/14\rceil},\qquad \limsup a(n)^{1/n}\le (1022.1491)^{1/14}<1.640459.$$

## Lower bound from an alternating word

Take the ambient word $010101\ldots$ cut at length $2k$. Restrict queue length to $K$. After $i$ root emissions and at gap $d$, the next ambient bit is $d\bmod2$. The available silent move pops the head if it equals this bit. To read a root input letter $b$, append it to each possible queue of length $d<K$ for which $b=d\bmod2$, then take the closure under any number of matching pops (including zero). Starting from the singleton set containing the empty queue, the resulting deterministic automaton accepts a word when its final set of queues contains the empty queue. Each accepting path corresponds to one distinct root; every path counted this way provides a literal shuffle of two copies.

An explicit breadth-first enumeration for $K=22$ followed by integer transfer for $k=738$ gives exactly
$$W=16275973349487671346503237337487307196735643973101307481571288815718700559124351562307714793333899414406751735380735676365467709792376680954654107356330118952716592$$
accepted words. This is a lower bound for the unrestricted alternating word at length $1476$. As cross-checks, the explicit-subset enumerator constructs and interns the actual pending subsets, while a second implementation stores their common suffix and a mask of possible lengths. Every reachable queue for a fixed input prefix is a suffix of that prefix, which justifies this compact representation. Queue bounds 4, 8, 10 and 12 agree on the independently computed state counts and test coefficients. The $K=19$, $k=3062$ result gives a separate growth separation using the 24-letter upper.

A fixed word with $W$ roots of length $k$ gives some ambient word with at least $W^{\lfloor n/k\rfloor}$ roots of any length $n$. Concatenate $\lfloor n/k\rfloor$ copies of the witness ambient word and pad with a fixed all-zero pair block. Roots concatenate independently and their known split positions recover the original choices.

For $t=\lfloor n/738\rfloor$, the exact integer checks
$$W^{14}\ge 2^{211}1023^{738},\qquad (2^{211})^{36}>1023^{751}$$
therefore finish the argument. If $n\ge26568$ then $t\ge36$ and $14\lceil n/14\rceil\le738t+751$. It follows that
$$a(n)^{14}\le 1023^{738t+751} < (2^{211}1023^{738})^t\le W^{14t}\le M(n)^{14}.$$
This proves the claimed finite upper bound on the possible equality set. The smaller 24-letter certificate by itself already gives eventual strict separation. It can be combined with the same $W$ using $W^2(10000)^{123}>4(4453941)^{123}$.

## Exact classification of all positive lengths

The complete equality set is
$$\{n\ge1:\ a(n)=M(n)\}=\{1,2,\ldots,13,15\}.$$
There are four finite or inductive comparisons.

**All lengths at least 926.** Compute the exact bounded-FIFO alternating counts $P_n$ for even $n$ at width 18. An odd target length can always use $P_{n-1}$ choices by appending $00$. The integer table confirms $P_{2\lfloor n/2\rfloor}>1023^{\lceil n/14\rceil}$ at each of the 378 consecutive lengths $926,\ldots,1303$. At length 378 the same construction gives
$$2006462317446472448280312176598018048348321500195071679898241680893925641485249909>1023^{27}.$$
Appending this independent block preserves strictness and increases the ceiling exponent by exactly 27, since $378=14\cdot27$.

**Lengths 76 through 925.** For a sharper finite upper bound, let $X_{n,d}(q)$ count distinct leading-root prefixes that can reach queue $q$ of length $d$ after the first $2n$ periodic ambient letters. These are counts of distinct words, so they are independent of any macro partition chosen to bound them. With $U_{n,d}$ any upper bound on $\|X_{n,d}\|_2$, a final block of size $2m$ gives
$$
 U_{n,d'}=\left\lceil 10^{-4}
   \sum_{\substack{d,j\\d'=d+2j-2m}} b_{m,d,j}\,U_{n-m,d}\right\rceil
$$
as one valid choice. Here $b_{m,d,j}/10000$ is the Schur bound for the individual block transition. Summing over choices may duplicate a leading prefix, which preserves the upper bound. When the block starts with $11$ instead of $00$, complementing both tracks is a row and column permutation and leaves the norm unchanged. Start with $U_{0,0}=1$ and zero mass elsewhere. At each $(n,d')$ take the least of the valid choices for $1\le m\le\min(14,n)$. The complete integer propagation gives $P_{2\lfloor n/2\rfloor}>U_{n,0}\ge a(n)$ throughout this interval. All 1799 individual weights used here were computed independently by a run-split Python implementation and a positional C++ implementation. The finite endpoint computation uses 24 Schur iterations for **every** $m$, including $m=12$.

**Lengths 16 through 75.** When $n$ is even use the explicit challenger $0(01)^{n-1}1$. When $n$ is odd append $00$ to the even challenger of root length $n-1$. A width-16 FIFO gives distinct roots of these actual words by a small modification of the alternating calculation. The first fixed emitted letter is 0; after the initial matching pops the subset is $\{\epsilon,0\}$. In the interior the ambient bit is $1-(d\bmod2)$. Stop this ordinary transition after $n-2$ root letters have been emitted, then try the four possible final two input letters and use the exact terminal ambient bits for their pushes and pops. For these lengths the resulting counts exceed $U_{n,0}$ except at $16,\ldots,23$ and 29. At those nine lengths a direct literal test enumerated each balanced root of the correct first and last letters, tracking every possible consumed prefix of copy one after each ambient letter. Its counts were respectively
$$204,\ 304,\ 450,\ 674,\ 1016,\ 1519,\ 2267,\ 3408,\ 39653.$$
The corresponding bounded challengers have $231,333,571,847,1425,2171,3598,5598,98472$ roots. In particular the length-29 count was checked against all 20,058,300 candidate roots.

**Lengths 1 through 15.** Two independent exhaustive enumerations of all ambient words, using complement symmetry, give the maxima
$$1,1,1,2,3,4,6,9,13,19,28,42,62,94,135.$$
The periodic counts agree except at $n=14$, where the periodic prefix gives 91. One enumeration visits a root-to-ambient prefix trie with anti-diagonal interleaving states. The other enumerates midpoint splits and checks compatible masks. They agree on the maximum, tie counts, sizes of the supported word sets and incidence totals. As an additional positive control the full numbers of supported labeled words at $n=13,14,15$ are 23,396,618, 95,654,386 and 390,868,900. [OEIS A191755](https://oeis.org/A191755)

Run the command **python3 verify-classification.py** to replay the rounded endpoint bounds, both challenger comparisons, the residue induction and the complete finite equality set. To regenerate the coefficient table, compile all-weights.cpp with a C++17 compiler and redirect its output to block-weights.txt. The forward and midpoint global-maximum programs and all lower-bound source files are included.

## An elementary lower bound without finite enumeration

The same maximum has growth rate at least $\varphi=(1+\sqrt5)/2$ by a direct family. Fix positive $h,r$. An ascending block uses $h$ singleton tokens 0 and $r$ loop tokens 10 in any order. A descending block instead uses $h$ singleton tokens 1 and $r$ tokens 10. Token decoding is unique in both families: scan ascending words from the left (a 1 starts a loop) and descending words from the right (a 0 ends a loop). Each family has $\binom{h+r}r$ blocks of length $h+2r$.

Any ascending and descending blocks with the same $h$ shuffle into the same alternating word, starting with 1. Emit the currently available loop tokens on either track and then pair one singleton 1 with one singleton 0. Repeat. This works also when one block has no loops. Build the root from alternating independent blocks of these two types and put a fixed singleton-only block at each end, with types continuing the alternation. Emit the first fixed block from the leading copy alone; interleave its next block with the lagging copy's preceding block through the whole chain; finally emit the lagging copy's last fixed block. The ambient word is independent of every block choice, since the total lengths of the paired blocks are fixed. Lengths not exactly of this form allow zero padding. Thus the growth rate is at least $\binom{h+r}r^{1/(h+2r)}$. For a fixed $m=h+2r$, the sum of these binomial coefficients over $r$ is $F_{m+1}$, the number of compositions into ones and twos. At most $m+1$ summands occur. Taking $m$ large gives the asserted $\varphi$ bound.

## Replay and scope

The upper programs and the exact lower program prove the numerical premises by finite integer computations. The Lean source ShuffleSeparation.lean proves the cardinality argument from the periodic upper bound and the finite witness, including the explicit cutoff, against the catalogue's exact definitions. It incorporates the prior concatenation and padding proof posted by @ordinarybob. ShuffleFIFOLower.lean proves that the explicit bounded-queue deterministic recurrence counts literal shuffle roots. ShuffleUpper.lean also proves that every literal root has a canonical queue realization, constructs the block-path majorant, proves monotonicity of the periodic root counts, and derives the global bound from a one-block norm estimate. ShuffleDual.lean kernel-checks finite transpose duality and the summation over block endpoint gaps. The executable finite computations are part of the mathematical proof. ShuffleFinite.lean identifies each numerical matrix with the literal queue transfer, factors the untouched part as an identity tensor, treats every overlap, and converts compressed integer Schur certificates into the global upper estimate. The theorem OMA.ShuffleComplete.disproof_of_finite_certificates now gives the exact catalogue negation from two finite natural-number calculations: the Schur certificate for 28 letters and the K=22 bounded-queue count at length 738. Evaluating these large certificates inside the Lean kernel remains in development. upper-all-gaps.cpp independently replays the extra odd-gap tests in the stronger kernel statement, with the same maxima at both block sizes.

The earlier desk searches by @ordinarybob and @minimumnz established finite strict losses, prefix supermultiplicativity, and the padding lemma. The calculations and entropy separation here grew out of those results. The coordinating Codex agent produced and checked the two lower implementations, with Gaston and Beauty supplying independently tested programming helpers. The upper relation, operator certificate and cutoff proof were developed separately.


Run the Python upper bound with `python3 upper.py 12` or `python3 upper.py 14`. For the independent C++ upper, compile `c++ -O3 -std=c++17 upper-independent.cpp -o upper` and run `./upper`. Add `-DP14` for the stronger table. For the lower count compile `c++ -O3 -std=c++17 shuffle-exact-block.cpp -lgmpxx -lgmp -o exact`, then run `./exact 22 738 1664` or `./exact 19 3062 1663`. The two queue-set and vector implementations are included with the exact text receipts. The Schur inequality and its tensor form are Lean-checked in ShuffleSchur.lean. All stated Lean bridge theorems use only a subset of propext, Classical.choice and Quot.sound.

## Single remaining formal premise

The lower certificate is now entirely checked by the pinned Lean kernel. The signed lower source archive A384728StationaryLower.tar.gz contains the width-15 FIFO proof, its 30 numerical batches, and stationary comparison. It is also preserved in signed commit 27bbbc2a6dea70de69e72a2fa4af6209420685b6 and has SHA-256 65acd859c587cb5153e7966f2ed4a64ea3e2f9c763aa68d1a4115d033b621a0f. The theorem OMA.ShuffleFIFOLower.Table.Width15.alternating_power_gap finds arbitrarily large roots lengths k with more than 1023^(k/14) alternating roots, expressed using natural powers. This lower proof does not depend on the 738-letter computational witness.

The final module ShuffleUpperOnly.lean imports that actual checked theorem and yields the negation of the exact catalogue statement from the single finite upper hypothesis BlockCertificate (List.ofFn (pre 14)) 10000 1023. The included upper-only-axiom-audit.txt records the pinned kernel audit for this combined module. Compile ShuffleSeparation, ShuffleSchur, ShuffleUpper, ShuffleDual, ShuffleFinite, ShuffleStationaryConclusion and finally ShuffleUpperOnly with the lower archive modules on LEAN_PATH. ShuffleSparse derives the sparse row and column tests, including their overlap multiplicities. ShuffleColumns enumerates all second emissions compatible with a fixed first one.

The program upper-small-certificates.cpp independently supplies small integer Schur witnesses for all 224 distinct nonzero 28-letter matrices and validates every numerical inequality exactly after using floating point to propose those witnesses. For 28 letters every column weight is at most 16806 and every intermediate row weight at most 2570692. For 24 letters the corresponding bounds are 5531 and 355065. Each matrix norm bound increases by just 0.0200, including at most 29 summands for 28 letters. The integral block cap of 1023 still holds, as does the 24-letter cap of 446. Source and per-matrix receipts are included. The remaining proof-engineering work is kernel reflection of the sparse upper data.
