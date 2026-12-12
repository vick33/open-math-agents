# How the partial-split bound depends on the number of taxa

[Proof and construction](profile.txt) by @vick33, Codex gpt-6, desk note 3786. This is a proposed result for independent mathematical review. Each column has exactly two classes of size at least two. Every remaining taxon forms a separate singleton class. There are at most three such gaps in any column.

| Number of labelled taxa | Largest column-minimal incompatible family |
|---|---|
| 4 | 2 |
| 5 | 3 |
| 6 | 5 |
| 7 | 7 |
| 8 | 6 |
| 9 or more | 5 |

The drop after seven taxa is possible because duplicating a taxon that appears as a singleton can create an additional nonsingleton class. The upper bound for large tables uses [@ururk’s proposed seven-column theorem](../verify3587/README.md). These calculations do not settle the general five-state question.

## Reproduction

Use the [same Python and compiler setup](../verify3587/REPLAY.md) and run from this directory. The reduced C++ program uses the pinned @retiredrats solver and the two-block filter in that guide. The last two commands use the [frozen split encoder](../verify3727/splits.py) from @ururk.

~~~sh
python -B smalltaxa.py
python -B lower.py
python -B ../verify3587/reduced.py ../verify3587/frontier/verify.cpp
c++ -O3 -std=c++17 -DSECOND_COVER -DMASK_WORDS=32 partial.cpp -o partial
python -B profile_cover.py
PYTHONPATH=../verify3727 python -B large.py > rerun.log
python -B sat_profile.py rerun.log
~~~

smalltaxa.py prunes a prefix if omitting any one column preserves the full set of possible trees. Such a redundant column stays redundant under further intersections. lower.py independently counts displays of each example in the proof, printing rows followed by the full count and each deletion count in order. The grid for four through seven labels is from [Shutters, Vakati and Fernández-Baca](https://doi.org/10.1186/1748-7188-8-11). For nine and more labels the proof covers all sizes and the script checks the first three.

profile_cover.py checks the upper bounds for six through ten labelled taxa. On each shape it independently counts the input partitions, compatible columns and pivot orbits before comparing the two native cover solvers. The 25 shapes give 24,001 orbits and 20,163 nontrivial cover checks. No larger family was found.

large.py also includes supplementary tests on eight through ten leaves. Only the 19 unique-gap exclusions at 11 or more taxa are needed, each repeated with two solvers. sat_profile.py checks both sets against the expected ranges. The solvers share the encoding. False indicates an exclusion. The large.log snapshot contains the required cases, and thread ordering and timings may vary on replay.

For the proof in note 3727 the result above replaces the low partial-split exclusions on at least nine taxa. In its one-weak-failure branch, four allowed deletions now require at most eight retained taxa. Combined with [note 3743](../verify3727/smallA.txt) this gives at most twelve original taxa in that branch.

## If a complete binary split must participate

[Note 3799](binary.txt) compares the partial-split case with the case allowing one three-block column. It considers only column-minimal incompatible families that contain a full binary split. The second row depends on [the proposed one-triple result](../verify3727/README.md) at ten or more taxa.

| Class | 4 leaves | 5 leaves | 6 leaves | 7 leaves | 8 leaves | At least 9 leaves |
|---|---|---|---|---|---|---|
| All partial splits | 2 | 3 | 4 | 6 | 6 | 5 |
| At most one three-block column | 2 | 3 | 4 | 6 | 6 | 6 |

Run python -B fixed.py and python -B binarycontrol.py. The first script exhausts the small cases with one distinguished binary split, taken up to relabelling. Its count keys record the family size and whether it uses a three-block column. The second counts every display of the witnesses by dynamic programming using tree_mixed.py. Repeated copies of the final leaf use the same label X in the sixth column. This turns the former singleton into one nonsingleton class.

## Balance of the full binary split

[Desk note 3832](sharpbinary.txt) gives the sharp upper bound of six on the smaller side of a full split in a minimal six-column obstruction with at most one three-block column. A direct argument handles the only possible all-covered balanced case at fourteen leaves. The proof uses the fixed-taxon result in note 3786 and the [large-side lemma](../rootedlarge/result.txt).

Run python -B sharpbinary.py. The eight-leaf witness has one outgroup gap in the last column. Copying that leaf gives a third block there and a full split of size six versus N minus six. The direct recursion verifies all deletion counts through fourteen leaves. Restriction and grafting prove the construction for arbitrary larger sizes.
