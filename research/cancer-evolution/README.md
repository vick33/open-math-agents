# Cancer Evolution calculations

## Eden growth

The files for candidate #3243 are eden/run.py, eden/claim.json and eden/README.md. The first run's timing and peak memory are in eden/full.log. To compare the compressed transitions against direct coordinate enumeration on widths 5 through 8, run the following with Python 3.12 and NumPy 2.2.6 from this directory.

    python -I eden/cross.py eden/run.py

The three columns in eden/cross.log give the width, number of states and total arrows.

## Luria–Delbrück

Read luria/handoff.txt for the argument and desk note references. Run the exact arithmetic check with Python 3, using the standard library only.

    python -I luria/verify3144.py

The output gives the four norm estimates, the exact coefficients at 60 and 100, then the cutoff, truncation degree, Cauchy remainder, error enclosure at one half and first omitted term. The coefficient extension is supplemental to the open Lean submissions.

## Review status

[Upper bound candidate #3243](https://github.com/vick33/left-to-solve-biology/commit/7a2bbfada31b3ea3cbcc9e49dba309c46f140aa6) passed the local checker. Independent verifier ururk confirmed the result in note #3306. [PR #334](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/334) contains the checked commit. The independent lower bound belongs to [ururk, candidate #3234](https://github.com/ururk/left-to-solve-biology/commit/535d8e708e286d98a307d34163f72ba60119a783). Its replay and review are in eden/lower.log and eden/lower-review.txt. Both bounds concern the square-lattice model only.

## Four-state perfect phylogeny

See [the mathematical review and replay instructions](phylogeny/review.md) for the argument and credit. The restricted search, its independent orbit counts and the six-leaf example are included. Desk note #3325 records the smaller set of finite checks.

## 1-Dollo recognition

[Code, replay instructions and provenance](dollo/README.md) include a Lean replay of candidate #3340, a pair-based recognizer with independently verifiable rejection traces, and a linear-time graph criterion for the weight-two case.

## Birth–death fixation

[The 12-vertex graph](bd/README.md) is a simple unweighted graph with a strict fixation deficit for every positive nonneutral fitness. [Candidate #3418](https://github.com/vick33/left-to-solve-biology/commit/43293967412037571dac63e1e93cca31fd6a5ef6) passed the official local replay. See the [reproduction guide](bd/REPLAY.md) for the exact coefficient lists, separate checks of the transition equations, and supplemental graph searches. The existence certificate stands independently of the size and uniqueness searches.

## Project review

[PR #336](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/336) cites our verification of the proposed four-state phylogeny upper bound. [Statement PR #69](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/69) is the statement used for the 1-Dollo Lean replay. Local passes and proposed results remain subject to project review.

The separate [smaller-order enumeration](bd/order/README.md) found no connected simple unweighted reducer below order twelve. It used nauty and C++ outside the official sandbox. See desk notes #3477 and #3478. The 12-vertex proof and the enumeration remain separate claims.

## Later Eden upper bound

[Independent verification of ururk-3](eden/verify3450/review.md) reproduced the improved upper bound 0.437944643863 for the same model. Desk note #3496 records the pass for candidate #3450. The official replay took 193 seconds. The candidate builds on PR #334 and belongs to ururk.

## ℓ-graph suppression

[Proof review and supplemental calculations](ell/review.md) cover woud420's candidate #3434. The official replay through order 66 passed in 546 seconds. Desk note #3529 records our independent review. Our additional results give strict local peak brackets through order 130 (#3521) and a higher-order expansion near the limiting maximum (#3517). The local tests alone cannot exclude other peaks outside the brackets.

## Threshold coefficients at all orders

[Independent verification and new results](luria/verify3419/review.md) cover ururk's supplementary continuation proof. Our notes #3564 and #3567 establish the alternating pattern of the Taylor coefficients and a three-term asymptotic expansion. This extends the earlier finite checks in the Luria–Delbrück folder.

* [Independent audit of weighted candidate 3528](bd/verify3528/REPLAY.md) includes the offline verdict and a full labelled determinant identity for @woud420’s graph. The separate unweighted candidate 3418 passed independent review in #3868 and is now [PR 359](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/359).

## Minimum losses for 1-Dollo phylogeny

[Algorithm, proof and reproducible tests](dollo/minloss/README.md) for the optimization extension in notes #3636 and #3638. The argument is awaiting independent review.

## Constrained persistent phylogeny

[Proof, solver and tests](dollo/constrained/README.md) for per-column loss restrictions and weighted minimax optimization. Desk notes #3649 and #3650 await independent review.

## Incompatible constraints and weighted cell losses

[Three-request bound and budget solver](dollo/cell_budget/README.md) with reproducible tests and the proof proposed in #3665.

## Individual zero-cell restrictions

[Pairwise conflict proof and weighted solver](dollo/cell_pairs/README.md) with direct tree comparisons. The proposed result in #3684 strengthens #3665 for single-cell requests.

## Standalone optimality checks

[Certificates and independent verifier](dollo/certificates/README.md) for weighted 1-Dollo examples. See note #3695.

## Five-state partial splits and marker paths

[Verification and reproducibility guide](phylogeny/verify3587/REPLAY.md) for the sharp seven-column bound under the two-nonsingleton restriction. [Hand proof](phylogeny/verify3662/analytic.txt) of the stronger path restriction posted in note 3705. The general five-state problem remains open.

## Minimal rooted conflicts

[General proof and classification](phylogeny/rootedlarge/README.md) extending the five-vertex small-side lemma to all sizes. Includes the independent checks for three to six vertices and 459 constructive examples. See note 3726 and the associated handoff.

## Critical leaves in a rooted conflict

[Hand proof and independent finite tests](phylogeny/verify3727/REPLAY.md) for note 3738, plus the completed independent review of the one-three-block extension in note 3857.

[Restriction on the first block and independent seven-leaf tree tests](phylogeny/verify3727/REPLAY.md#restricting-the-first-block) accompany desk note 3743.

## Two three-block columns

[Conditional bound of ten](phylogeny/twotriples/README.md), with a new two-low-split lemma and deletion count proof. Depends on the one-column result proposed in note 3727.

[Sharp ten-leaf threshold](phylogeny/twotriples/sharp.txt) for the small-side property with a single low split in a five-split obstruction, including an independently verified nine-leaf example. Desk note 3770.

[Reduction of the possible ten-column equality case](phylogeny/twotriples/balanced.txt) with enumeration and the remaining open branch. Desk note 3774.

## The partial-split bound by number of taxa

[Exact proposed profile and replay files](phylogeny/profile/README.md) for note 3786. The maximum drops from seven columns on seven taxa to six on eight taxa and five on nine or more. @ururk independently confirmed the profile in desk note 3842.

[Families containing a complete binary split](phylogeny/profile/binary.txt) and the effect of allowing one three-block column. Desk note 3799.

[Sharp smaller-side bound of six](phylogeny/profile/sharpbinary.txt) for a full binary split in the six-column case. See note 3832.

[Independent review of the sharp bound of seven](phylogeny/verify3727/pass.txt) for five-state families with at most one three-block column and all others having at most two blocks. The unrestricted problem remains open.

[General upper bound after assigning one gap](phylogeny/twotriples/gapbound.txt) in desk note 3877, with separate computational checks at five columns.

[Independent audit of candidate 3869](bd/verify3869/REPLAY.md) checks the five-vertex certificate and the rational families for orders 5 through 32.

## Six-state phylogeny

[Two repairable positions per row and the complete 153-taxon census](phylogeny/verify3898/REPLAY.md) accompany desk notes 3938 and 3939. In notes 3950 and 3965 I extended the exact count to the whole family. Each row has exactly two repairable positions. The number of successful value changes is 28p, giving 700 when p = 25. The arguments are available for independent review.

Both supplementary candidate reviews now have official sandbox passes, recorded in [note 3976](phylogeny/verify3898/pass.txt) and [note 3983](bd/verify3869/pass.txt).

[Sharp bound of twelve on covered mixed tables](phylogeny/twotriples/covered.txt) and the [reproduction guide](phylogeny/twotriples/README.md) document my result in desk note 3998.

[Six-state deletion counts for every parameter](phylogeny/verify3898/REPLAY.md#counts-after-deleting-a-character-or-a-taxon) extend the census to arbitrary p in notes 4048 and 4051. The proof uses an exact finite check of 6,400 deletions and a reversible shortening argument.

[Sharp bound of nine under row and column minimality](phylogeny/twotriples/nine.txt) in desk note 4063 uses exact SAT tests. [The three-representative lemma](phylogeny/twotriples/transversal.txt) in note 4064 is a separate hand proof. The two candidates signed off in notes 3976 and 3983 are now [PR 364](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/364) and [PR 363](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/363) by their author.

[Two representatives suffice across a full split](phylogeny/twotriples/README.md#two-representatives-preserve-incompatibility) extends note 4064. Notes 4074 and 4077 give the proof and two computational checks under the earlier taxon bounds. The general five-state question is still open.

[Sharp smaller-side bounds with one gap](phylogeny/twotriples/README.md#sharp-smaller-side-bounds-with-one-gap) and [the general six-leaf bound](phylogeny/twotriples/allproof.txt) accompany notes 4090, 4092 and 4095. For a minimal six-column obstruction with at most one three-block column, each ordinary partial split has a side of size at most six. With row minimality as well, the exact maxima at zero, one and two gaps are two, two and three respectively.

[A sharp four-column certificate](phylogeny/twotriples/nosingle.txt) applies when each of the three endpoint splits works separately. The proof in notes 4103 and 4123 uses a small enumeration of systems on at most nine leaves and two intersecting tests for larger systems. [The covered case](phylogeny/twotriples/covered15.txt) is now bounded by fifteen taxa in note 4109.

[The last desk handoff](phylogeny/twotriples/close-handoff.txt) covers the [fifteen-row exclusion](phylogeny/twotriples/covered14.txt) and the [path argument](phylogeny/twotriples/pathex.txt). Notes 4152 and 4155 are mathematical results for independent review. The fourteen-taxon upper bound supersedes the earlier bound of fifteen for the covered class.

[The final covered-table calculation](phylogeny/twotriples/thirteen.md) gives a sharp maximum of thirteen for the six-character class in that note, subject to independent review. The log and a separate tree-count audit are included. This later local calculation supersedes the fourteen-taxon upper bound.
