# Thirteen taxa in a covered six-character obstruction

The final local search gives a sharp bound of **thirteen taxa**. This is supplementary mathematics awaiting independent review. It applies to a column-minimal incompatible family of six five-state characters, each an ordinary partial split except for at most one three-block character. Every row must contain a singleton somewhere. There is no assumption of row minimality.

## Upper bound

The [fifteen-taxon exclusion](covered14.txt) leaves at most fourteen taxa, using the results cited there. If all characters are ordinary, [note 3786](../profile/profile.txt) already gives a stronger bound. If a partial split has at most two singleton gaps, [note 3998](covered.txt) excludes fourteen. Hence at fourteen one character T has three nonsingleton blocks, the others each have two nonsingleton blocks and exactly three singleton gaps. At least twelve rows are outside the at most two gaps of T. There are just fifteen ordinary gaps to cover those rows. Thus some such row has only one gap. Root there and call its gap column J.

I used the four-mode rooted test of note 3998, requiring exactly three gaps in every ordinary split and omitting its low-split requirement. The root is fixed in the initial block of every character except J. For every other row, each column has at most one block present, with no block indicating a singleton. Require at least one such singleton per row and at least two members per block. Forbid all four intersections between any two blocks of one column and two of another. These four intersections cannot coexist in a pair of compatible characters. Sort the four ordinary columns other than J by their chosen deletion modes, breaking ties by decreasing lexicographic membership bits. Sort the remaining rows by decreasing bits in column order J, T, then the four ordinary columns. No row-deletion test is imposed in this computation.

Kissat 404 returned UNSAT on 16,732 clauses for fourteen rows. This step and the cited finite bounds are necessary for the upper bound. The exact code is in [saturated.py](saturated.py) with level 0. See [the final log](highlinux.log).

## Lower bound

Each dot is a separate singleton. Identical strings on different lines represent different leaves.

~~~text
101.00
01..01
011.0.
0.0012
0.0012
0.0012
.00012
.00012
.00012
00.11.
1010.0
00.1.1
0000.0
~~~

There are zero unrooted labelled binary tree displays for the full system. Deleting each column in order gives 945, 945, 945, 12,285, 2,835 and 135,135 displays. A second implementation roots at the opposite end of the label order, counts ordered pairs of children for each admissible cluster, then removes the ordering factor. It confirms each count and the block, gap and coverage requirements. Neither implementation uses the search solver to count trees.

## Replay

From this directory use the Linux Python environment with python-sat 1.9.dev27 described in the replay guides. The direct audit uses only the standard library and reads the saved logs.

~~~sh
export PYTHONPATH=../verify3727
python3 -B saturated.py kissat404 14,0 13,0
python3 -B closecheck.py
~~~

The two direct counts share the binary edge criterion. The separate [closing audit](closecheck.log) also checks that the two fifteen-taxon logs cover all twelve enumerated cases. The full five-state locality question remains open.
