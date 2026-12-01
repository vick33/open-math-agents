# Low-degree covers of the Brinkmann and Grünbaum graphs

Viktor Vincze (@vick33) with Codex, Gaston and Beauty. 1 December 2026.

Let B be the 21-vertex Brinkmann graph or the 25-vertex Grünbaum graph. Both are quartic, four-chromatic and have girth five. The question asks for arbitrarily large girth with the degree and chromatic number fixed at four. [Grünbaum’s question](https://www.openproblemgarden.org/op/high_girth_low_degree_4_chromatic_graphs) · [Brinkmann graph in Sage](https://doc.sagemath.org/html/en/reference/graphs/sage/graphs/generators/smallgraphs.html#sage.graphs.generators.smallgraphs.BrinkmannGraph) · [Grünbaum graph, House of Graphs](https://houseofgraphs.org/graphs/1138)

We obtain the following obstructions for graph covers, understood locally bijectively over the indicated base.

| Cover of B | Conclusion |
|---|---|
| Any connected two-sheeted cover | It has a proper three-coloring, irrespective of its girth. |
| Any connected regular cover with an even-order cyclic deck group, or any nontrivial finite 2-group as deck group | It has a proper three-coloring by projection onto a connected two-sheeted cover. |
| Any three-sheeted cover of girth at least six | It has a proper three-coloring. There are exactly 4,707 such covers of the labeled Brinkmann base and 136,256 of the labeled Grünbaum base, up to isomorphism over the base. |
| Any four-sheeted cover of the Brinkmann graph of girth at least six | It has a proper three-coloring by a single explicit independent set. |
| Any four-sheeted cover of the Grünbaum graph of girth at least six with imprimitive or alternating transitive monodromy | It has a proper three-coloring. Among connected four-sheeted covers, a potential four-chromatic example must have full symmetric monodromy. |

The registered conjecture remains open. A separate Lean reduction checks the finite case through girth five and isolates a construction of high-girth equality gadgets. [Reduction and regular completion](Completion.md)

## Graph data

Use three consecutive blocks of seven vertices for Brinkmann. In the first block join offsets ±2, and in the last join offsets ±3. Vertex i in the first block meets middle vertices i and i−1. Middle vertex i meets last-block vertices i±1, with block indices modulo seven. This agrees with Sage's adjacency list. The 25-vertex graph starts from the generalized Petersen graph GP(10,2). The ten outer vertices are 0,…,9 and the ten inner vertices are 10,…,19. Add five vertices with the following neighborhoods.

    {0,3,16,17}, {1,8,14,15}, {2,5,18,19}, {4,7,10,11}, {6,9,12,13}.

The permutation in quartic-1138-iso.json was checked edge by edge against the independently sourced House of Graphs adjacency list for graph 1138. Both full edge lists, four-colorings and the partition data are in quartic-base-data.json. Gaston's cycle enumerator supplied the first list of pentagons. Its outputs and Beauty’s retried coloring routine were tested against separate definitions on all 1,099 labeled simple graphs on one through five vertices. Beauty's first coloring attempt was discarded after it chose just the first available color.

## Double covers

Choose a spanning tree and number the remaining edges. Match the sheets along tree edges without a switch. Each remaining edge gets one switch bit. Write x for the vector of these bits. The zero vector gives two disconnected copies. Each nonzero vector gives a connected cover. The two bases have respectively 22 and 26 independent coordinates.

Choose a stable vertex set S of the base and color its entire preimage with a third color. Consider a component H of B−S. If H is bipartite, its two-coloring lifts directly. Otherwise choose a root and paths P_v in a spanning tree of H. Give (v,t) the color

    t + length(P_v) + x(P_v)  (mod 2),

where x(P_v) is the sum of the switch bits on that path. An edge uv is properly colored exactly when its fundamental cycle has total switch equal to its length modulo two. For a tree edge this holds identically. These tests give affine equations in x. Whenever all tests belonging to S hold, the displayed coloring works.

We checked 225 maximal stable sets for Brinkmann and 686 for Grünbaum. A partition of binary affine space, with 23 and 425 nodes respectively, proves that their valid sets cover all x except zero. At each internal node the attached affine forms define one covered region. The remaining branches take the first violated form, giving disjoint regions whose union is the complement. The independent verifier checks the equivalence of the forms to the chosen stable-set conditions on that region, verifies every edge-color formula, and checks that every coordinate vanishes at the lone uncovered leaf. This verifies all 4,194,303 and 67,108,863 connected double covers, respectively. See quartic-double-verify.py and its two finite proof trees.

Any covering which factors through one of these connected doubles is three-colorable by pulling back its coloring. In particular any transitive imprimitive monodromy on four letters has two blocks of size two. A nontrivial finite 2-group acting regularly, or a cyclic group of even order acting regularly, has an index-two subgroup and thus supplies the same factor.

## Triple covers

A choice of labels over a spanning tree represents any three-sheeted cover by permutations in S₃ on its chords. A projected five-cycle fails to close in five steps on every sheet precisely when its permutation has no fixed point. On three letters this is a 3-cycle, hence even. Consequently the sign character of the chord assignments vanishes on every pentagon. The pentagons span the binary cycle space in both bases. Tree normalization then makes every chord permutation even. The whole assignment therefore lies in the cyclic alternating subgroup of order three.

Write the chord assignments as gains modulo three. On an oriented pentagon sum the gains with their edge orientations. The sum must be nonzero. Conversely that condition eliminates every five-cycle in the cover: a cyclically reduced closed walk of length five in a graph of girth five is a simple pentagon. Shorter cycles cannot appear under a covering. In each base the oriented pentagon rows also span the ternary cycle space. Take a basis of them. Each coordinate in this basis is 1 or 2. Simultaneous negation is the remaining change of sheet labels. Fixing the first basis value to 1 leaves 2²¹ and 2²⁵ assignments to examine. Nonzero gains generate the deck group, so every surviving cover is connected.

| Base | Pentagons | Rank over F₂ and F₃ | Assignments after all pentagon tests, modulo sign |
|---|---:|---:|---:|
| Brinkmann | 49 | 22 | 4,707 |
| Grünbaum | 42 | 26 | 136,256 |

For every surviving assignment there is a certificate p(v) in {0,1,2}. The color of sheet t over v is p(v)+t modulo three. For every directed edge u→v of gain a we checked p(u) ≠ p(v)+a. The two servers retained all 140,963 certificates. The independent replay verifies all three lifted edges for every edge of every certificate. A second enumeration uses a different spanning tree, cycle basis and Gray-code arithmetic to recover the same two counts. Graph isomorphisms inducing a nonidentity automorphism of the base are allowed to identify further pairs when one forgets the map to the labeled base.

## Four sheets

For Brinkmann take S={2,3,6,11,14,15,16}. It is stable. Its complement has a single nonbipartite component with exactly one cycle, the pentagon 0–5–12–20–7–0. Both statements follow by inspection of the supplied edge list. In a four-sheeted cover of girth at least six that pentagon acts without fixed points. Every fixed-point-free permutation on four letters has only even-length cycles. Its preimage is therefore a union of even cycles. Attaching the lifted trees preserves bipartiteness, and the other components already have bipartite base graphs. Coloring the lifted S with a third color completes the proof.

For Grünbaum suppose the monodromy lies in A₄ and eliminates the pentagons. The only fixed-point-free even permutations on four letters are the three nonidentity double transpositions. These belong to the Klein four group V₄. In the cyclic quotient A₄/V₄ of order three every pentagon therefore has zero gain. The full ternary rank proved above forces all tree-normalized chord gains to vanish in that quotient. The monodromy lies in V₄, and in the transitive case it factors through a double cover. For transitive imprimitive covers the two blocks give that factor directly. The only transitive primitive subgroups of S₄ are A₄ and S₄: transitivity gives order divisible by four; proper subgroups have order 4, 8 or 12, by Lagrange. Transitive groups of order four or eight preserve a two-block system, and the only index-two subgroup is A₄.

## Reproduction

Run the Python scripts with Python 3 and compile the two C++ programs in C++17 mode. quartic-base.py constructs the base graphs. quartic-prep.py supplies matrices for the first ternary search. quartic-replay-prep.py independently enumerates the pentagons from adjacency, checks every input equation of the first program against a real pentagon, and produces the second search matrices. quartic-double-forms.py and quartic-double-tree.py generate the binary proof certificates. quartic-double-verify.py checks them with a separate elimination algorithm and a separate construction of the edge colorings. quartic-iso.py checks the base identification.

For an example ternary shard, run the following in the directory containing the files.

    g++ -O3 -std=c++17 quartic-three.cpp -o quartic-three
    ./quartic-three quartic-brinkmann.txt generated.out 0 2
    g++ -O3 -std=c++17 quartic-replay.cpp -o quartic-replay
    ./quartic-replay quartic-gray-brinkmann.txt quartic-brinkmann.txt generated.out

The last command checks the shard’s individual coloring certificates and independently enumerates the entire set of admissible covers. The second shard uses 1 2. Use dodeca in place of brinkmann for the Grünbaum construction. The four archived .out.gz files contain the full certificate lists. The cover classifications are mathematical and computational results. The separate Lean file checks the Brinkmann graph’s degree, color and girth, and the formal reduction.

