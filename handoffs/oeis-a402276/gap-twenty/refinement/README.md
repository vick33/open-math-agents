# A399821, maximum successive gap twenty

The maximum size of a finite admissible set of integers in which every successive gap is at most twenty lies between **1,017 and 1,022 inclusive**. In the fixed coordinates of the 1,017-element witness W, every larger connected admissible set omits **at least 25 elements of W**. There are exactly **10,061 admissible 1,017-element sets omitting at most 19 elements of W**. The parent archive contains W, its Lean verification, the period wheel, and both stages of the frontier construction. [Parent evidence](../README.md)

## Global upper bound

The independent period-23 wheel and recursive wheel in the parent archive give the same 534 normalized hosts. All except host 33 have upper bound 1,017, and a depth-12 branch expansion of host 33 at target 1,018 produces 813 normalized children. Each possible configuration of size at least 1,018 in the residual host is contained, up to translation/reflection, in a child. This cover remains valid at every higher target.

The new cover is a complete partition of these 813 row numbers. Beauty, coordinated separately by the session lead, completed 783 rows at upper 1,017 in 142,173,243 visits. The Astra worker completed all remaining 30 at upper 1,022 in 31,572,477 visits using precomputed modular residues and interval intersections for forced sites. There were 173,745,720 visits in total. The manifest authenticates the last two completion records and entire log of each row. This is a finite exhaustive C++ computation, with source, independent positive cases, and reproducible branch logs. The corresponding 813 computations have not been formally verified in Lean.

Run `python3 VerifyGapArchive.py` from this directory. The script verifies the parent frontier checksum, numbered row sizes, disjointness and completeness, both hash-linked tar archives, thresholds, visit and pruning totals, and the absence of an improving witness. To replay a particular row use the parent `cluster-high7.cpp` for Beauty, or `cluster-high9.cpp` here for the remaining rows. Build with `g++ -O3 -std=c++17 SOURCE -o solver`, decompress the parent frontier to `frontier.txt`, and run `./solver 20 0 0 UPPER 12 frontier.txt ROW`, where ROW is zero-based.

## Stability in the witness coordinates

For every prime p at which W misses just one residue, retaining all but k witness elements fixes this omitted residue whenever each of the other residues contains more than k points of W. At every p≤23 the occupied residues contain at least 41 points. The resulting wheel has the same periodic connected component as W, since the candidate shares witness points and cannot cross a gap greater than twenty. Restrict this component to the simultaneously fixed residues and keep the component containing W. Every candidate sharing any of its retained witnesses lies inside that component. `Gap20Stability.py` computes these frozen hosts.

We search connected branches with two integer deletion budgets, one on all sites and one on surviving witness sites. For a branch H the second budget is |H∩W|−(1017−k). Each option for an omitted residue deletes a known set of sites. The packing test reserves demands from the other primes, adds unused capacities on sites that this option has to delete, then rules it out if the resulting demand exceeds the budget. The double-counting inequality behind the option test is formalized in `AdmissibleOptionBudget.lean`. It applies also after restriction to red witness sites. The complete k=24 search closed after 2,165,163 visits with no configuration larger than 1,017. Thus every configuration in the k≤19 table is individually insertion-saturated, even allowing an added integer outside the displayed witness interval.

The second search enumerates **all** 1,017-element leaves at radii 5, 9, 13, 16 and 19. It keeps its original threshold throughout and checks every output. Cumulative counts are 595, 3,739, 8,061, 9,561 and 10,061 respectively. Masks are hexadecimal integers with set bit i for coordinate i in the sorted 1,457-element parent host. Rows count oriented coordinate sets. Translation/reflection have not been divided out. The original component has only one embedding of W up to the two tested orientations.

A different Python enumeration connects equal-size configurations if a single exchange, or at most two simultaneous exchanges, changes one into the other. The component of W under single exchanges has 92 vertices and 416 undirected edges, 1,006 fixed sites and 1,021 sites in its union. With up to two exchanges the component has 1,707 vertices and 33,069 edges, 976 fixed sites and a union of 1,030 sites. Every configuration in that component spans 8,840. Its graph-distance layers have respective sizes 1, 46, 222, 527, 627, 230, 50 and 4. A separate validator compares every pair of listed masks and directly checks all prime moduli, cardinality, connectivity, and retention of the small-wheel residues for all 10,061 outputs.

## Replay the local computations

Run these commands in a scratch directory with the source files and the parent witness/host accessible. The generators emit their logs on stderr. The exact local receipt tables fix the expected counts and checksums.

```sh
python3 Gap20Stability.py ../host33-20.txt ../gap20-1017.txt
g++ -O3 -std=c++17 cluster-overlap.cpp -o overlap
g++ -O3 -std=c++17 cluster-near-enumerate.cpp -o enumerator
./overlap 20 0 0 1017 12 frozen20-24.txt 0 24 ../gap20-1017.txt
./enumerator 20 0 0 1016 12 frozen20-19.txt 0 19 ../gap20-1017.txt | python3 CollectNear.py ../host33-20.txt ../gap20-1017.txt 19
python3 Gap20Exchanges.py ../host33-20.txt ../gap20-1017.txt 100000
python3 Gap20Exchanges2.py ../host33-20.txt ../gap20-1017.txt 100000
python3 VerifyGapNear.py ../host33-20.txt ../gap20-1017.txt global-near-19.txt.gz
```

## Prime-cluster interpretation

For each gap limit g, an unconditional Chinese remainder construction gives a finite bound on the size of every admissible g-connected pattern. A maximum M is attained. If every prime in a g-connected set exceeds M+1, the set has at most M elements: a connected subset of M+1 such primes is admissible, a contradiction. A finite prime cluster here is a **whole connected component** of the graph joining primes at distance at most g, with no adjacent outsider.

Assume the qualitative prime-tuples conjecture that every finite admissible offset pattern has arbitrarily large prime translates. Then every maximizing pattern gives arbitrarily large translates that are whole prime clusters. In fact insertion-saturation already suffices with the prime-tuples hypothesis restricted to that one pattern. Adding an exterior neighbor would eventually yield a larger admissible connected pattern. This gives a conditional interpretation of the 10,061 individually saturated witnesses as actual clusters. The qualitative prediction for the maximum was already explicitly stated in Jwalin Bhatt's [OEIS A399821](https://oeis.org/A399821). Our contribution here is a Lean proof of this conditional transfer, including its uniform unconditional upper bound and the local version. [Goldston, Pintz and Yıldırım, introduction](https://annals.math.princeton.edu/wp-content/uploads/annals-v170-n2-p10-p.pdf)

`PrimeClusterPatterns.lean` proves a stronger consequence of the same unconditioned hypothesis. Given any finite admissible positive offsets S and finite disjoint forbidden offsets T, there are arbitrarily large translates with every S-site prime and every T-site composite. For one forbidden x, choose a prime ℓ greater than x and all old offsets. Add ℓ−1 dummy positive offsets covering all residue classes modulo ℓ except x. By CRT these new offsets all agree with a single old offset at every other prime ≤ |S|+ℓ, and may be placed above every remaining forbidden offset. The expanded pattern is admissible. A sufficiently large prime translate must place the forbidden x at a multiple of ℓ. Iteration handles finite T. A shift by g permits forbidden sites on both sides of any connected pattern and ensures actual primes realizing it form an entire maximal cluster regardless of insertion-saturation. The related prediction about exact consecutive prime difference patterns was previously stated in [OEIS A387386](https://oeis.org/A387386). Eleven axiom reports in `patterns-verified.log` contain just Lean's standard propositional extensionality, classical choice and quotient soundness. The tuple conjecture is an explicit premise; actual prime translates were not obtained unconditionally. The complete geometry of the displayed finite configurations is independently reproducible from the archived integers.

## Sparse prime-cluster law and radius 28

The unconditional tail bound, conditional cluster counts and limiting joint gap distribution, unconditional Lean proof of cofinal isolated primes, stronger finite stability and exact counts up to Euclidean isometry are in [the supplement](cluster-law.md).
