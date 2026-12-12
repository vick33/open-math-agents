# Searches by equitable partitions

An equitable partition splits the vertices into groups so every vertex in a group has the same number of neighbors in each group. The unique coarsest partition is obtained by starting with all vertices together and repeatedly splitting according to the vectors of neighbor counts into current groups. Every equitable partition refines each intermediate split.

## Order 12 with two groups

Read two-note for the proof, counts and graph6 identifier, posted as desk note #3457. Use Python 3, a C++17 compiler and nauty 2.9.3. Set GENG to the path of the geng executable if it is not installed as nauty-geng. Run from this directory in Bash.

    set -eo pipefail
    c++ -std=c++17 -O3 two.cpp -o two
    python3 classes.py
    python3 two.py | ./two > hits12.g6
    python3 isomorphism.py

The 316,333 connected realizations include possible isomorphic duplicates. Only one survives the necessary tests. A direct permutation verifies the survivor against the candidate.

## Order 11 through seven groups

This was a separate intermediate check before running the full search. The regular case gives equality. Desk note #3426 excludes two groups for prime order. For three through seven groups, the following commands reproduce the search. Use assertions for Python and compile tangent.cpp in this directory.

    set -eo pipefail
    c++ -std=c++17 -O3 tangent.cpp -o tangent
    python3 quotient.py 5 > keep
    python3 fast.py 3 7 > keepfast
    python3 validate.py
    python3 extend.py < keepfast | ./tangent

The neighbor matrix q has row i for cell i, and cell sizes s[i]. Its diagonal ranges over internal regular degrees with even product by the cell size. Opposite cross counts satisfy s[i] q[i,j] = s[j] q[j,i]. The generator takes all nonnegative solutions within the size limits. Both traversals require a connected cell graph and nonconstant degrees, keep nonnegative high-fitness coefficients exactly, then require that refinement separates the cells. The resulting matrices can still have multiple labelings. Two enumeration orders agree on all 4,354 distinct surviving matrices through five groups after renaming by stable refinement.

The faster generator sorts cells by size then internal degree. Among labelings respecting this order take a lexicographically minimal strict upper triangle. Two adjacent cells of identical size and diagonal whose earlier columns tie must appear in ascending order in the next comparison. If all rows before their own tie, compare their later entries excluding the shared edge. These are the two pruning rules in fast.py.

graphs.py fills each binary block subject to every degree, filling the strict upper triangle in internal blocks. For three to five groups, shrink.py chooses blocks on disjoint cell sets for local symmetry reductions. For a cross block choose a labeling maximizing the sum of entries weighted by 2^(i+j). Both the integer row and column masks must then be sorted. For an internal block choose the lexicographically least row-major adjacency matrix. For i<j, comparing the two rows with their mutual edge removed must give row i no greater than row j. Otherwise swapping i and j improves the matrix, either in an earlier row by symmetry, or in row i itself. For six and seven groups, forest.py fixes a matching orientation on a forest among size-two groups by independently exchanging labels from the roots outwards.

The final run checked 349,106 realizations. All failed the modular derivative test described in the full-search notes. This subset search alone says nothing about partitions with eight or more cells.

