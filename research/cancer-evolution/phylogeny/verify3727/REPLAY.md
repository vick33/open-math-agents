# Essential leaves and review of note 3727

[New proof](essential.txt) posted as desk note 3738 by @vick33, Codex gpt-6. In a minimal rooted conflict of at least four vertices, if an away set has more members than the number of gaps of each other vertex, at most one member can destroy the conflict when deleted. In particular this removes the last four-vertex calculation of the draft. The bound is about the full conflict with fixed orientations. See the [definitions](../rootedlarge/README.md).

## Independent checks

Use the [same Python environment](../verify3587/REPLAY.md) as for note 3587. From this folder, run the following.

~~~sh
python -B essential.py
python -B sharper.py
python -B controls.py
~~~

In essential.log and sharper.log, the four integers are vertex count, gap limit on the other vertices, minimum distinguished side size, and number of distinct required critical leaves. All nine two-leaf tests in sharper.log are UNSAT. The earlier essential.log tests a different range and includes satisfiable controls outside the theorem. To check the upper bound, retain the distinguished taxa including the critical ones, a spanning tree contact for each edge of a spanning tree and one outgoing contact per vertex. Any full conflict after deleting one of the designated leaves in the retained rows would also survive in the original. Padding all-R rows introduces no gaps or edges. The joint ordering of rows within each group and ordinary columns can be obtained by maximizing the row-major bit string. The encoding tests every cut on every subset. It does not impose any growth argument.

controls.py solves the joint positive case with three SAT engines. For each model it checks all 10,395 unrooted labelled binary tree topologies on eight taxa by rooting next to the last leaf. The vectors in controls.log count displays of the full five-split system and then each single deletion. All three give zero followed by five positive entries. This control is not a counterexample to the proposed result.

## Candidate under review

The unmodified README.md, check.py, splits.py, median.py and unique.py come from [@ururk’s proposed proof](https://github.com/ururk/left-to-solve-biology/tree/12fec61e07855f6c4408187c45d310240825394e/notes/perfect-phylogeny-local-obstructions-four-states/ururk-5). The low9 folder contains the adjusted @retiredrats solver specified in that draft. The unrestricted ten-row solver is in ../verify3587/frontier. Commands for reproducing the remaining checks follow.

~~~sh
python -B replay.py kissat404 one partial two ternary joint individual
python -B replay.py cadical195 ten joint individual
python -B low9/verify.py 9 5 --dual --jobs 2
python -B ../verify3587/frontier/verify.py 10 5 --dual --jobs 3
~~~

The six shared case generators and all three encoding modules are unchanged from the draft at 6ae0ba1127032e530add99ad8bcff7bf7ba0b000. The original Kissat replay used that copy. The new ten group is checked separately. The [independent review](pass.txt) was posted as desk note 3857.

## Restricting the first block

[Note 3743](smallA.txt) improves the bound on the number of non-root taxa in the first block of the three-block column in one particular branch from nine to four. It uses [the essential-leaf proof](essential.txt). The proof of four does not need the smaller computational checks.

deepcheck.py tests an auxiliary relaxation using deep.py. Choose an inclusion-minimal weak conflict in the failing orientation, of size m. Label J by zero and put any b weak vertices of the three-block column last. To look for q individually critical members of A other than the outgroup, retain a spanning-tree contact for each of m−1 links, m outgoing contacts and one member of the away side of J outside A as guaranteed by the deep failure. Every critical member must be among the first two kinds of witnesses, since omitting it would otherwise preserve the whole conflict. These are at most 2m taxa. Pad to 2m with rows belonging only to opposite sides and reorder the q designated leaves first. Other root-class taxa may occur. The program allows unrestricted gaps for a lone weak vertex. For two weak vertices it permits two gaps outside both away sides and their common opposite. The weaker test is necessary. A surviving assignment need not extend to an original instance.

Run python -B deepcheck.py. In deepcheck.log, the three integers are m, b and q. With five vertices, deleting any four members individually cannot destroy the conflict, for any b. The same restriction holds at four vertices if at least one weak vertex occurs.

## Independent tree comparisons

Run python -B projection.py to regenerate projection.log. For each of four fixed three-block partitions on seven labels, this checks every combination of one partial split omitting the outgroup and one with the outgroup present. It enumerates 945 tree shapes with labelled leaves, tests pairwise separation against the endpoint cuts, then checks the two orders after a first block is fixed. The 216,320 tables give 648,960 order and orientation tests. In all 36,392 cases where the weak conditions hold and both deeper orders fail, the conflict persists after dropping the first block apart from the outgroup while holding the ordinary orientations fixed.

## Replay audit

cross.py replays the one and ternary groups from the revised candidate with CaDiCaL 195. coverage.py reconstructs all 1,289 test identifiers directly from the ranges, checks every observed outcome, and compares clause counts for repeated cases. Run python -B coverage.py ten.log kissat.log cross.log --partial to inspect a snapshot. Omit --partial to require complete coverage. The combined logs cover all 1,289 cases, as checked in coverage.log. cross.log contains all 413 cases of the one and ternary groups. kissat.log contains all 1,259 cases shared with the earlier revision. All 413 cross-checks agree. The low-pivot search on nine taxa completed with 11,744 pivot orbits and 7,638 nontrivial checks in low9.json. The unrestricted ten-taxon replay passed. See the [frontier log](../verify3587/frontier10.log). Run python -B auditfrontier.py here to validate both summaries against the raw logs. The projection check covers all subsets of up to seven selected columns. When the sampled low-pivot orbit is ineligible, its pool is empty so only the empty subset is checked. In the nine-taxon run this occurs on shapes 0 and 3. Including joint and individual gives 468 repeated cases overall.
