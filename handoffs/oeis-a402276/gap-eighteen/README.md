# The largest admissible tuple with gaps at most 18 has 815 elements

An admissible set of integers omits at least one residue class modulo every prime. Among finite sets in increasing order with successive differences at most 18, the maximum admissible cardinality is **815**. This supplies the next value $a(9)$ of Jwalin Bhatt's [OEIS A399821](https://oeis.org/A399821). On December 1, 2026 the entry listed 1, 2, 6, 19, 41, 75, 165, 253, 391. Bhatt separately tabulated 6,908 as the maximum span at gap 18 in [A399292](https://oeis.org/A399292).

Every 815-point extremizer is contained, up to translation and reflection, in the same explicitly specified 1,174-point host of span 7,148. The 815-point witness in [the earlier package](Cluster18Lower.lean) has span 6,908. These results concern admissible patterns. Occurrences of a particular such tuple as actual primes involve a further prime-tuples question.

## Lower bound

The earlier Lean certificate gives 815 distinct increasing offsets, consecutive gaps at most 18, and an omitted class for every prime. For primes at most 815 it checks that a common translate of every offset is coprime to $815!$. Larger primes have more residue classes than the list has offsets. The original source and axiom receipt are included in [the parent directory](../README.md).

## Exhausting the possible hosts

For a fixed set of small sieve primes, CRT translates the omitted classes to zero. Consequently every admissible tuple is a translate of a subset of the integers coprime to the wheel modulus. A gap larger than 18 in this periodic set cannot be crossed. First enumerating its finite cyclic components, then imposing the omitted classes for each further prime, preserves every possible tuple under translation or reflection. After a deletion split at gaps above 18, discard components below the target cardinality, normalize to least offset zero and identify reversal.

The Python program starts with the first primorial wheel having a break. It branches in this manner through 23. At target 816 it leaves 413 normalized hosts. The coordinator's independent C++ program instead scans all 223,092,870 residues of the full 23-wheel. Its 36,495,360 survivors form 214,892 components, of which 826 have at least 816 elements. Translation and reflection give exactly the same 413 host lines, byte-for-byte, with SHA-256 `efbe29a923f575937934df0b40ec03ccc8a6aa78717c9217b07db5677ed094aa`. Those having cardinality below 816 cannot improve the known 815.

## The exact pruning test

Let $H$ be the ordered host, $n=|H|$ and $T$ the target size. For every obstructing prime $p\le n$, a solution must miss one of its residue classes. For an omitted class $r$, remove it and find the consecutive components in what remains. A solution must fit inside one of these components. If no component for any $r$ has at least $T$ points, this host is impossible. Otherwise one may replace the host by the union of all eligible components, split again at new gaps and recurse. If neither operation reduces the host, branch over the exact components obtained by deleting a class for one chosen obstructing prime. Prime selection and the order of the children influence runtime only. Once a class is missing, every subset continues to miss it.

When $n<2T$, any one residue $r$ has at most one eligible component. Its forced deletion set $D_{p,r}$ is the complement of that component in $H$. Set $c_{p,r}=|D_{p,r}|$ and $m_p=\min_r c_{p,r}$, with the minimum over eligible choices. For an obstructing prime all these costs are positive. Take $S=8192$ and define
$$
  w_p(x)=\max\!\left(\{0\}\cup
  \left\{\left\lceil S m_p/c_{p,r}\right\rceil:
                       x\in D_{p,r}\right\}\right).
$$
Every valid set of deletions $D$ contains one complete $D_{p,r}$ and therefore has $\sum_{x\in D}w_p(x)\ge S m_p$. Sum over any chosen group of obstructing primes. Because $|D|\le n-T$, the largest possible total is bounded by the sum of the $n-T$ largest combined point weights. If that sum falls strictly below $\sum_p S m_p$, the branch is impossible. [Lean checks the ceiling, single-option and aggregate inequalities](AdmissibleClusterCharge.lean).

The optimized implementation computes each eligible component using only its extreme indices and the deleted residue. It uses this optimization at $p>18$, so consecutive host points cannot have the same residue modulo $p$. An interior removed point splits the host exactly when the difference between its two neighbors exceeds 18. The weighting code takes the maximum of the class charge and charges for being beyond a viable interval's left or right endpoint. At $p\le18$ it directly constructs the components. Integer arithmetic suffices throughout. During weighted pruning $n-T\le95$, the number of constraints is at most 1,461, and $m_p\le95$. Per-point totals are at most $1461\cdot8192$, demand is at most $1461\cdot95\cdot8192<2^{31}$, and top weights are accumulated in 64 bits. Lean checks the inequalities and the lower witness. The exhaustive upper search ran as native code.

## Counts and equality

| Domain | Target | Nodes | Single-prime cuts | Weighted cuts | Result |
|---|---:|---:|---:|---:|---|
| Host 12, 1,174 entries | 816 | 53,905,056 | 10,540,441 | 33,400,680 | no tuple |
| Other 412 hosts | 816 | 8,920 | 1,539 | 3,605 | no tuple |
| Same 412 hosts | 815 | 10,369 | 1,697 | 4,529 | no tuple |

Host numbers start at 1. The hard host is line 12 of the canonical input, SHA-256 `3ca77a5ddeee55ddba8ec791c1b3b86a19a506f4da61ca974417e8dc27512326` for space-separated ASCII with final LF. Generating the frontier again with the equality cutoff 815 adds five length-815 hosts, each already covers every class modulo 29. Hence containing host 12, up to isometry, is necessary for equality.

A deterministic randomized audit compared the optimized intervals, unions and individual weights with literal deletion-and-splitting on 60,000 small hosts. It checked 165,270 obstructing-prime descriptions and 108,519 retained unions and weight vectors. All 4,371 positive weighted prunes were independently replayed by enumerating the choices of omitted residues for the selected primes. The executable was compiled with the undefined-behavior sanitizer. The complete final runs and their checksums accompany the source. The direct full-wheel generator and independent whole-frontier comparison were supplied by the coordinator. The exhaustive C++ search, small-host audit and Lean inequalities were produced by the open-problem worker.

## The 256 equality classes

The exact tie enumeration split host 12 at primes 29, 31, 37 and 41 into 33 normalized candidate hosts. It kept the threshold at 815 throughout and recorded every admissible survivor. The 112,173,195 visited nodes produced 256 different canonical tuples, with no repetitions. Each starts at 0, ends at 6,908 and differs from its reflection. Thus there are **512 oriented extremizers**. Every maximum-cardinality tuple also attains Bhatt's listed maximum span. The equality computation extends the cardinality certificate with an independent, easily replayed test of each reported tuple.

Here is a compact description of all 256 reflection classes. Take the 825 positions in [family.json](family.json), which marks the 29 positions that vary. Keep every one of the 796 common positions. For each of the nine primes in the table delete one listed group. The notation $(x,y)$ in a cell means deleting both offsets in that group.

| Prime | Possible groups to delete |
|---:|---|
| 127 | (3518,5550), (1896,2150,4436) |
| 173 | (30,1068), (4358,5742), (3690,6458), (2150,4572), (5000,5346) |
| 179 | 3812, 1722 |
| 191 | 3702, 5306 |
| 197 | 2372, 638, 5412, 5052 |
| 199 | 1808, (968,5346) |
| 211 | (1068,1490), 6402 |
| 223 | 6536, 3698, 4368 |
| 227 | 4572, 1490, 1722 |

The full union already omits a class modulo every other prime at most 815. For the nine exceptional primes, the table is exactly the list of residues omitted by the common core, with all optional positions occupying that residue. At primes above 815 every 815-point candidate automatically misses a class. Among the 5,760 selections, the counts by size of the union of deletions, for sizes 10 through 14, are 336, 1,824, 2,400, 1,056 and 144. The 336 selections with ten deletions give 264 distinct subsets. Keep those retaining at least one of 4,358 and 4,368. These are precisely the available interior points of the common core's sole gap above 18, from 4,356 to 4,376. Exactly **256** subsets survive, and their sorted offset lists match the exhaustive search output. [Independent verifier](verify-family.py), [full equality archive](opt18-all-unique.txt.gz).

The three largest-enumeration checks used separate executions on two hosts. A simpler branching program on Gaston exhausted its global search in 1,086,962,429 nodes with the incumbent still 815. On Beauty, a separately written search pre-split the 413 roots through prime 37. Both its serial and parallel versions rejected all 1,306 subproblems at size 816, with 53,951,519 nodes, 33,418,470 weighted exclusions and 5,205,494 forced reductions. The coordinator supplied those independent implementations, receipts and the full-wheel program.

## Actual prime clusters and singular series

Every actual consecutive-prime cluster with gaps at most 18 has at most 815 elements. Above 815, the offsets of any 816 actual primes would be admissible, by their primality and the pigeonhole principle. A cluster starting at or below 815 cannot cross the gap 887 to 907, and there are only 154 primes at most 887. Lean checks both endpoints and the absence of primes between them. The verifier counts the 154 primes by trial division. [Formal gap certificate](Gap18InitialPrimes.lean), [verifier](verify-family.py). Any actual cluster of 815 primes therefore has one of the 512 shapes.

Under the Hardy–Littlewood prime-tuples conjecture each fixed extremizer has infinitely many prime translates. An additional intervening prime or a prime within distance 18 immediately beyond either end would violate the cardinality bound. Thus the predicted translates give maximal consecutive-prime clusters. The conjectural relative frequencies of the 256 reflection classes have **exactly computable** ratios. For each prime $q$, writing $\nu_q(H)$ for the number of occupied residues, the local ratio of shapes $H,H_0$ is $(q-\nu_q(H))/(q-\nu_q(H_0))$. At every prime above 6,908 it equals one. In the finite product precisely 381 primes distinguish some shapes, and the 256 resulting rational weights are pairwise distinct. The largest-to-smallest ratio is about 18.2712948946. The most heavily weighted class deletes offsets 30, 1068, 1490, 1722, 1808, 2372, 3518, 3702, 4368 and 5550. Its predicted share is about 1.08305 percent. The [exact ratio table](singular-ratios.tsv) is normalized to the first shape in lexicographic order, and its values are recomputed by the verifier. These frequencies depend on the conjecture. The finite shape classification and the ratios of the singular-series factors are unconditional.

## Replay

Run `bash replay.sh` with Python 3 and a C++20 compiler. The script regenerates both frontiers, compares them with the independent full-wheel computation, checks the five equality-only hosts, runs the small-host oracle, and replays all three full upper searches. The hard row takes most of the runtime. Compiler-dependent tie-breaking can change the number of nodes explored while preserving the upper bound. The on-disk input, outputs and the primary search source are pinned by SHA-256. Lean 4.33.1 with the project's pinned Mathlib checks `AdmissibleClusterCharge.lean` and `Cluster18Lower.lean`. Run `python3 verify-family.py` for the short independent check of the equality family and its rational singular-series weights. Run `bash replay-equality.sh` to repeat the complete tie enumeration.
