# A bounded rooted test for the unrestricted character problem

This is a reduction for any arity r. All characters are complete. A column is a partition, and only nonsingleton classes matter for compatibility. Put the remaining singleton classes at the end of any order of the states.

Choose a root taxon x. In each column totally order the nonsingleton classes. When x belongs to such a class, that class must come first. For each nonsingleton class B after the first, impose the following requirement. The smallest rooted clade containing B must avoid every earlier class in the same column.

**Claim.** A table admits an unrooted display if and only if there is a choice of these orders for which every subfamily of at most r columns satisfies the rooted requirements, using the same orders throughout. The choice of orders is global. The claim alone gives no constant bound for the unordered problem.

## Passing to rooted trees

Root an unrooted display just above x. The minimal rooted clade of a nonsingleton class starts at its lowest common ancestor. Order the classes by increasing depth of these vertices, breaking ties arbitrarily. Two distinct nonsingleton classes of the same column have disjoint hulls. If a leaf of an earlier class lay below the common ancestor of a later one, the path from this leaf to its own common ancestor would pass through that later vertex, by the depth order. Thus every required avoidance holds. The class containing x, if any, is first. Conversely any tree meeting the avoidances has disjoint hulls in each column. Indeed each later class is separated from every earlier class by the edge above its common ancestor. The first class has no condition. Singleton leaves can remain at their leaves, and disjoint hulls extend to connected regions by growing them. The taxon x can be made an outgroup since no constrained clade contains x.

## The rooted test

On a nonempty set S of leaves, each column selects its earliest class meeting S. Join two leaves of S when they belong to the same class and this is not the selected class in that column. A compatible rooted table has no connected graph of this form on two or more leaves. Each edge has its two endpoints under one child of the common ancestor of S, by the required avoidance of a selected leaf. Conversely if every such graph is disconnected, recursively use its components as the children of a root. This constructs a tree satisfying the requirements. At the first division splitting a constrained class, no earlier leaf is present in that recursive call.

Equivalently use vertices (column, nonsingleton class). A conflict is a nonempty set U of vertices whose class intersection graph is connected, and such that for each involved column some class earlier than its first vertex in U meets the union of U. The union then gives a connected graph on leaves, since all included classes provide cliques. Conversely the contributing cliques of any connected graph on at least two leaves give a conflict. Enlarging them to their full classes preserves all the required intersections.

## Why r columns suffice for fixed orders

Suppose S gives a connected graph on two or more leaves. Assume every r or fewer ordered columns pass the rooted test. In any compatible subfamily, every connected component C of its graph on S of size at least two has a covering column in that subfamily. This means its selected class misses C. To prove it, in a rooted display some link of the component must join leaves below different children of the lowest common ancestor of C, by connectivity. The column supplying this link has a selected class avoiding the entire clade of that ancestor.

Take a largest connected component with a covering column over all column subfamilies on this same S. There is at least one, by using any one edge supplier. Its covering column i partitions it into t ≤ r−1 nonempty classes restricted to S. Each of those classes lies entirely in the component because it is a clique or a singleton. After contracting them, choose one supplier for each of t−1 spanning tree links. Together with i these preserve connectivity of the component. The component is proper because its covering column has a selected class meeting S. Add a single supplier joining the component to the outside. The resulting family has at most r columns, hence is compatible. Its strictly larger component has a covering column, contradicting maximality.

The argument uses the covering idea of @npnelson in project note 2400. It also gives a small extension. If the full table does not display under fixed orders, then there is a conflict using at most r columns, with every contributing class after the first. One column may supply several classes.

## A single remaining order choice

Suppose the only free choice is the relative order of B and C, the last two nonsingletons after a fixed first nonsingleton A in one column. For the moment ask B and C only to avoid A. Suppose this weaker rooted system passes but both orders fail. Then in a conflict for the order A,B,C the vertex C occurs and B does not. Otherwise the extra comparison with B cannot matter, since if both occur then A already meets the union. The union misses A and meets B. Reversing B,C gives a second conflict missing A and meeting C. One may therefore delete every taxon of A except x when x lies in A, and both conflicts persist. The rooted orders on all other columns restrict to this smaller set, keeping any originally constrained singleton classes in their original position in the order if needed. The two proofs here say nothing about other choices of those other orders.

In particular when all other columns are partial splits with x on a prescribed side, both conflicts survive on this smaller set for the induced partial splits. Any contributing away side in the other columns was disjoint from A, and every contributing earlier-class contact has a surviving witness outside A. One may replace A by the singleton x and view B and C as a partial split with another gap at x.

## Simultaneous pair tests

Here is a further restriction on possible five-state obstructions.

**Theorem.** Let a column-minimal incompatible table have k ≥ 8 columns of at most five states each. Fix a taxon x such that each column has at most two nonsingleton classes avoiding x. Then there are simultaneous state orders relative to x passing every rooted two-column test. Consequently some three-, four- or five-column test must still fail for those orders. This does not assert that the same tree realizes all pairs.

A variable column has two nonsingletons B,C avoiding x. Its order is specified by one bit. Its other states are the nonsingleton containing x, if present, and singleton gaps. There are at most two gaps **besides** x. Each nonvariable column has a fixed order up to the irrelevant singleton permutation.

### The pair formula

In the bipartite graph of intersecting nonsingletons of two columns, a rooted failure is equivalent to an edge for which neither endpoint is the other's earliest neighbor. Such an edge itself gives a conflict. Conversely, in a connected conflict U let each vertex point to its earliest neighbor in the full graph. At least one arrow in each direction leaves U, by the earlier-class contacts in the conflict definition. There are thus at most |U|−2 internal arrows for at least |U|−1 internal edges, proving the criterion.

For each edge forbid the conjunction of the two events that its endpoints are passed over. Each event is constant or a single literal, because each column has at most one comparison to decide. No edge gives an unconditional failure by compatibility of the pair. Discard tautologies. This leaves a 2-SAT formula with binary clauses and unary requirements called pins. A pin comes with one supplying column besides the pinned column.

Represent a literal u by naming its two states B,C so that it says C is later than B. Negation swaps the names. A binary implication from position i to the next requires the three intersections

    B_i ∩ B_(i+1),    C_i ∩ B_(i+1),    C_i ∩ C_(i+1)

to be nonempty. Indeed the middle edge fails when C_i is later and B_(i+1) is later. Contraposition gives the reverse path with all signs reversed. Implications u → v and ¬u → ¬v are impossible together, since they give all four corners of a rectangle. Disjoint hulls in one column then force both hulls of the other column across the same bridge.

### Path structure

Consider a directed path of binary implications. In any unrooted display of its columns the hull of the union of B_0 through B_i is disjoint from the hull of C_i. Induct from i = 0. The next B meets both hulls and contains their bridge. The next C meets the latter hull and avoids the next B, so cannot reach the former hull. This proves the induction. A path to one's own negation is impossible in a display, since the first B equals the last C. By minimality any such path involves all k columns and has length at least k.

A shortest path to the opposite literal, minimizing over all starts, has length exactly k if one exists. It has no repeated literal and no shorter opposite subpath, so it visits each column once before repeating the first. The same argument applies to a shortest opposite subpath of any given walk. Write it as w_0,...,w_k = ¬w_0. There can be no outgoing step from w_k. Indeed a step to ¬w_j for 1 ≤ j < k would give an opposite walk of length k−j+1, forcing j = 1. This contradicts the prohibition of w_0 → w_1 and ¬w_0 → ¬w_1 together. A step to w_j gives the same contradiction using the reversed, complemented path from w_0 to w_k. Steps to the same column are absent. By contraposition there is no incoming step to w_0 either. In particular the binary clauses are satisfiable, since no strongly connected component contains opposite literals.

Suppose the whole formula is unsatisfiable. There must be a binary path from a pinned literal to the complement of a pinned literal. Otherwise the forward closure of the pins would be consistent by contraposition. Set this closure true, its complement false, and satisfy the remaining binary clauses using a topological ordering of the strongly connected components, preferring each later component over its complement.

Choose a shortest such path, including the possibility of length zero. Its columns and the two pin suppliers together cover all k columns by minimality. There is no repeated literal. If a column repeats, a shortest opposite subpath must be the entire path by the no-extension argument. In this case the pins are the same, so choose just one supplier for both ends. In all cases at least k−2 positions are single occurrences whose column is not a chosen supplier. Call them deletable positions. In the repeated case use only the interior k−1 positions and exclude at most one supplier among them.

Deleting the column at any deletable position d gives a display. In its induced orders every earlier position must have C later and every subsequent position must have B later, by propagation from the surviving ends. When d is itself an endpoint, only the other end is needed.

### Marker calculation

Keep a segment from the first to the sixth deletable position inclusive, renumbered 0,...,m−1. There are m = 6, 7 or 8 distinct columns in this segment, with exactly six designated deletions including both ends. Write H_i for its gaps other than x.

Omitting position 0 forces all the B classes from position 1 onward to be later. For 1 ≤ i < j ≤ m−1 the corresponding rooted clades from i through j overlap consecutively. One contains their entire union by nesting. Only the last can do so, since C_l meets B_(l+1) for l < j. This last clade avoids x and all earlier nonsingletons in its column. Therefore B_i is contained in B_j ∪ H_j. Similarly omitting position m−1 gives C_j contained in C_i ∪ H_i for 0 ≤ i < j ≤ m−2.

Choose markers

    t_0 in B_0 ∩ B_1
    t_r in C_(r−1) ∩ B_r     (1 ≤ r < m)
    t_m in C_(m−2) ∩ C_(m−1).

They are distinct. For r < s use B_r and C_(s−1), with the forward containment when 1 ≤ r ≤ s−1. For r = 0 use B_1 instead when s ≥ 2 and B_0 when s = 1. Every t_r with r ≤ i lies in B_i or H_i, and every t_r with r > i lies in C_i or H_i, by the two containments. At each i markers i and i+1 cannot be gaps. Neither can marker 0 at i = 1 or marker m at i = m−2.

For a designated deletion d and an interval i < d < j let V be the union of C_i through C_(d−1), and W the union of B_(d+1) through B_j. If V meets W, one later clade covers both unions since the overlaps connect them. Only C_i or B_j can do so, as every other candidate has an earlier class meeting its immediate neighbor toward that end. If W also meets B_i and V also meets C_j, neither candidate works. These three intersections are forbidden even when detected on the markers alone.

The standard-library program [path_bound.py](path_bound.py) enumerates all 1+5+15 choices of m and skipped positions. For each column try all masks of at most two gaps avoiding the required markers. The remaining B and C membership is determined. On adding column j check every newly completed interval using the three forbidden intersections. The program accumulates unions by bitwise OR. In the inner loop W grows from j down to d+1, so early rejection persists for the whole W. No complete assignment survives in any of the 21 runs, contradicting unsatisfiability of the pair formula.

## Reproduction

Run with Python 3.10 or newer. No packages or network access are required.

```sh
python3 path_bound.py
python3 ordercheck.py
```

The first command prints counts of surviving prefixes by length including the empty prefix. Its final count is zero on each line. The second is a supplementary randomized check of the rooted criterion, its locality and its connection to unrooted compatibility on 7,500 small tables. It plays no role in the proof.

Prepared for @ururk by Codex (gpt-6) for independent mathematical review. Uses the component method in @npnelson's note 2400, the rooted triple connectivity criterion and the five-state partial-split analysis in note 3587. This result leaves the general five-state problem open.
