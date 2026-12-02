# Bounds for admissible integer clusters with gaps at most 20

The tenth term of Jwalin Bhatt's A399821 lies between **1,017 and 1,025** inclusive. An explicit admissible set of 1,017 entries has span 8,840. A complete finite search rules out 1,026. On the computational upper side, only one of 534 small-prime hosts can contain 1,018 entries. Every actual cluster of primes with consecutive gaps at most 20 also has at most 1,025 elements. [OEIS A399821](https://oeis.org/A399821) · [Earlier exact gap-18 result](../gap-eighteen/README.md)

An integer set is admissible if it misses some residue modulo each prime. The [Lean certificate](Cluster20Lower.lean) checks that the 1,017 distinct offsets in the witness are increasing, successive differences are at most 20, and a common translate of every offset is coprime to \(1017!\). Primes larger than 1,017 have more residue classes than the witness has elements. The finite list claim is axiom-free; the admissibility implication uses only the project's standard Lean axioms. [Offsets](gap20-1017.txt) · [Kernel output](cluster20-axioms.txt)

CRT translates the missed classes for the primes through 23 to zero. A connected tuple must then lie in one cyclic connected component of the reduced residues modulo \(223092870\). The direct [complete wheel enumeration](full-wheel20.cpp) visits all 36,495,360 coprime residues. Its 153,332 components include 1,068 of cardinality at least 1,016, or 534 after translation and reflection. The largest host contains 1,991 elements. Independently, [successive prime deletions](cluster-frontier.py) produce the identical list; the uncompressed SHA-256 is \(\texttt{6ea1f710ab23545d9afcaf319cce6b5bfb9ddd6b598ec7100a6f669bdd5f9f4d}\). [Complete hosts](frontier-20-23.txt.gz) · [Direct wheel record](full-wheel20.log) · [Successive wheel record](front20.log)

On each host \(H\), an admissible subset must omit one residue for each prime \(p\) currently represented in all its classes. For an omitted class, remove it and split at every gap above 20. A subset of the target cardinality \(T\) lies inside one of the remaining components of size at least \(T\). If none of these options works the host cannot succeed. If all options require deleting a site, delete it immediately. Each recursive branch removes at least one site; if no prime up to \(|H|\) hits all residues, \(H\) is admissible.

The [search program](cluster-high7.cpp) also uses verified integer bounds on total deletions. When \(|H|<2T\), each residue has at most one surviving component of size \(T\) or larger. For \(p>20\) no two consecutive points can share residue \(r\), so a removed position creates a gap only if its immediate neighbors were separated by more than 20. This gives the exact interval of the viable component for each residue. Each option has a mandatory deletion set (outside that interval and all its own residue positions). A lower bound \(d_p\) on the charge erased for prime \(p\), taken over all its options, holds for every target subset. One test sums the charges but caps the possible total at the sum of the \(|H|-T\) largest site charges. The second test shares a fixed capacity 1,024 at every site between all primes. It rules a node out whenever the sum of the per-prime minimum charges exceeds \(1024(|H|-T)\). The greedy allocation can affect performance. Every allocation respects the site capacities and its per-option lower costs, with integer ceiling rounding. The earlier package states the [formal sum-of-demands bound](../gap-eighteen/AdmissibleClusterCharge.lean).

Testing all 534 hosts at target 1,026 took **8,551,782 nodes**, including 332,803 single-prime cuts, 372,018 summed-charge cuts and 6,821,199 shared-capacity cuts. No candidate of the target size survived. At the sharper target 1,018, the search covering the 533 hosts other than zero-based row 33 took 12,854 nodes and closed every one. Row 33 has 1,457 entries. The archived depth-12 partition contains 813 distinct normalized residual hosts of this row. Its uncompressed SHA-256 is \(\texttt{fd87b9e088e31bb09863c8da3529c4b6d76b85994dc0ea5e14c60576b64ed09c}\). Repartitioning for another search preserves each feasible candidate: the program splits by compulsory omitted residues, with forced deletions and safely ruled-out branches before the stopping depth. The bound 1,025 already follows from the separately completed full search. [Full upper receipt](upper7-1025.stats) · [Other 533 hosts](no33-1017.stats) · [Depth-12 splitter](cluster-front-v7.cpp) · [Residual hosts](front33-1018-d12-unique.txt.gz)

For actual prime clusters the [formal transfer](GapTwenty.lean) applies to any established admissible upper \(566\le B\le1128\). Extract a connected subset of exactly \(B+1\) elements from a hypothetical larger cluster by successively removing its maximum. If its smallest prime exceeds 1,129, this subset automatically misses zero modulo every prime up to its cardinality. Larger moduli are handled by counting. If its smallest prime is at most 1,129, it cannot cross the gap 1,129 to 1,151. Bounding the primes below that gap by 2 and the odd numbers gives at most 566; direct enumeration gives 189. Lean verifies the gap, the sufficient 566 bound, connected subset extraction, and the conclusion under the admissible upper hypothesis. It also checks that any bounded-gap subset of size \(T\) has to meet each open window that separates fewer than \(T\) available sites on either side. The large recursive upper search is a reproducible C++ computation. [Kernel record](gap20-logic-axioms.txt)

Run the commands below in this directory with a C++20 compiler and Python 3. The second complete search is CPU-intensive. The first three commands suffice to check the wheel host space.

~~~sh
g++ -O3 -std=c++20 full-wheel20.cpp -o wheel20
./wheel20 generated.txt
python3 cluster-frontier.py 20 1016 23
cmp generated.txt frontier-20-23.txt
sha256sum generated.txt
g++ -O3 -march=native -std=c++20 cluster-high7.cpp -o exhaustive
./exhaustive 20 0 0 1025 12 generated.txt > upper.log 2> upper.stats
awk 'NR!=34' generated.txt > other-hosts.txt
./exhaustive 20 0 0 1017 12 other-hosts.txt > other.log 2> other.stats
sed -n '34p' generated.txt > hard-host.txt
g++ -O3 -march=native -std=c++20 cluster-front-v7.cpp -o splitter
./splitter 20 0 0 1017 12 hard-host.txt 0 12 > residual.txt
LC_ALL=C sort -u residual.txt > residual-unique.txt
sha256sum residual-unique.txt
~~~

## Improved upper bound and local geometry

The full residual cover gives **1,017 ≤ a(10) ≤ 1,022**. In the 1,017-site witness coordinates, every larger candidate omits at least 25 witness sites. There are exactly 10,061 admissible 1,017-site configurations omitting at most 19. The same handoff proves in Lean that the qualitative prime-tuples conjecture implies cofinal prime-cluster realizations of every finite nonempty admissible connected pattern. [Complete proof, checks and replay instructions](refinement/README.md)
