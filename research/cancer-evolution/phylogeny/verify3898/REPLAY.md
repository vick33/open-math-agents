# Six-state obstructions and exact single-entry repairs

The [new proof](double.txt) in desk note 3938 gives two different repairable positions in each row of the six-state family of @matthew-walters. It specifies new labels for each repair and works for every parameter p ≥ 4. For p = 25 those positions exhaust the repairable cells. The resulting 153 × 102 matrix has 306 repairable positions and 700 successful substitutions. The [two-position proof](exact.txt) and [substitution proof](labelproof.txt) extend both counts to all p ≥ 4. They were posted for independent review in notes 3950 and 3965. The result concerns this construction only.

## Candidate and scope

README.md, run.py and claim.json are the files from [candidate 3898](https://github.com/matthew-walters/left-to-solve-biology/tree/036a37b4ba00e6dd53c411a9cdede6b5b1aca369/evidence/perfect-phylogeny-local-obstructions-four-states/matthew-walters-1). The source was checked against its Git blob identifiers. See [the mathematical review](review.txt) in desk note 3939 and [the handoff](handoff.txt). The evidence format passed. The full direct Windows run used Python 3.12. The [official sandbox replay](check.log) subsequently passed in 34 seconds, with interval [102,102]. See [independent sign-off 3976](pass.txt). No result here determines f(4) or f(5).

## Reproduction

Use Python 3.12 with assertions enabled in this folder. All the scripts use only the standard library. The log windows.log contains the full printed certificate, including the matrix in the second-to-last line.

~~~sh
python3 -I run.py >windows.log
python3 -I independent.py >independent.log
python3 -B alledits.py >edits.log
python3 -B edgeaudit.py >edgeaudit.log
python3 -B tworepair.py >tworepair.log
~~~

independent.py enumerates all valid splits by adding taxa in reverse order. It counts ordered rooted binary trees on the nonreference leaves, then divides by the number of child orderings. All 255 deletion counts agree with the source. It checks the printed parent arrays, vertex labels and parsimony scores. repairs.json lists possible values on the original designated trees at one position per row.

alledits.py reconstructs all 1,046 displaying trees over the single-column deletions. The score for the omitted character is six in every case. To test a nonsingleton observation, orient the tree from its leaf edge and compute the minimum change score for all other observations. If that score is five, the optimal state set at the attachment vertex gives all successful new values. Removing a singleton observation cannot resolve a conflict between state hulls. The file alledits.json lists [row, column, old value, [[new value, number of trees], …]] in zero-based row and column order with one-based state values. Each distinct entry change counts once regardless of how many trees support it.

edgeaudit.py independently checks every modification using the edges in the hull of each state on those same trees. A state spans an edge exactly when at least one of its taxa descends from the edge and at least one lies outside it. This gives a direct bit-mask test for each new value. The two methods share the enumeration of deletion trees. tworepair.py checks the fixed choices in the proof for all parameters 4 through 26, plus 50 and 100. Only the cases through 25 are needed for the induction.

## Exact formulas throughout the family

The number of rows is 6p+3 and the number of characters is 4p+2. There are exactly 12p+6 repairable cells, two per row. Counting each choice of cell and replacement value separately gives 28p substitutions among the six original values. The proof uses the separation argument from the candidate and a finite verification for the constructive direction. The formulas concern these specific complete matrices.

~~~sh
python3 -B guards.py >guards.log
python3 -B substitutions.py >substitutions.log
python3 -B cutreview.py >cutreview.log
~~~

guards.py compares the mandatory witnesses in the forward and reverse proofs. It also recomputes all substitutions via tree enumeration for p = 4 through 12, 17 and 26. The earlier full run covers p = 25. For the deletion trees supplied with the candidate, substitutions.py verifies all the proposed edits. Where a second tree is needed, it makes a cherry from two consecutive leaves and rechecks every column. There are 4p−4 such cases. At p = 25 it checks the exact set of 700 substitutions against the enumeration in alledits.json.

cutreview.py tests the membership assumptions behind the three cuts in both readings of the chain. For every position allowed by the two-position theorem it tries all new symbols against the forced cut sides. It removes the one central exception in each direction using the separate path argument and checks that the remaining options coincide with the constructive list. This is a supplementary check of the proof's case analysis.

For clarity, in the starting column argument in note 3965 the penultimate reverse step uses alpha_1. Its guard contains a_0, so a_0 is left of H. The right block of alpha_0 contains the entire middle group, and stays on the right of H and G. The same observations hold in the reversed reading. To count the edits, one reading contributes two from the start, four from beta_0, seven from each other beta with one subtracted in the middle and two added at the end. This gives 7h per direction for h = 2p.

## Counts after deleting a character or a taxon

[The count table and local calculation](counts.txt) and [the shortening argument](shorten.txt) give a proof for all p ≥ 4, posted as desk notes 4048 and 4051 for independent review. The sums of labelled unrooted binary tree counts across the separate deletions are 44p − 54 for characters and 98p − 181 for taxa. The same tree may be counted for distinct deletions. The totals at p = 25 are 1,046 and 2,269. This supplementary result concerns the six-state construction alone. The official replay for candidate 3898 covers its original claim.

~~~sh
python3 -B census.py 4 35 >census.log
python3 -B strip.py >strip.log
python3 -B surgery.py >surgery.log
~~~

The census checks the intact table and every deletion separately. Each output row gives p, taxa, characters, number of comparisons including the intact instance, and seconds. All 32 intact cases and 6,400 deletions passed. The strip calculation checks the four forced splits using both the intersection of mandatory clusters and a second count with each split imposed. There are 2,205,225 allowed trees on the 19 leaves. In the proof, a leaf with a singleton state can be ignored in that character, just as a gap can be ignored.

The surgery script tests the indexing for every possible location of a defect using the first and last admissible pair of sites at p = 36 through 44, 50 and 100. It checks that all unaffected partitions restrict correctly and that neighboring units carry the required common state for reinsertion. These indexing tests supplement the bijection proof. The two count scripts use exact integer arithmetic.
