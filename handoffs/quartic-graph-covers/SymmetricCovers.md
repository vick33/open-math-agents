# Covers that preserve a rotation

Let B be the Brinkmann graph or the 25-vertex Grünbaum graph. No connected girth-at-least-six cover in any of the following families has chromatic number four.

| Base | Number of sheets | Symmetry required | Connected cases checked |
|---|---:|---|---:|
| Grünbaum | 4 | An order-five base rotation lifts to an automorphism of the cover. | 1,680 with a chosen order-five lift |
| Brinkmann | 5 | An order-seven base rotation lifts. | 2,622 with a chosen order-seven lift |
| Grünbaum | 5 | An order-five base rotation lifts. | 231,316 with a chosen order-five lift, plus 517 cyclic voltage orbits for the order-25 case |
| Brinkmann | 6 | An order-seven base rotation lifts. | 561,039 with a chosen order-seven lift |

These counts are for the labeled base and the indicated extra action or cyclic voltage representation. Forgetting the extra data can identify cases. The full four-sheeted problem for Brinkmann was already settled by the independent-set argument regardless of symmetry.

The automorphism groups of the two supplied edge lists have orders 14 and 60, respectively. Their order-seven and order-five cyclic subgroups respectively form single conjugacy classes. The 25-vertex base has six such order-five subgroups. Thus it suffices to study one representative of each rotation. The program quartic-rotation-aut.py checks this directly by completing all adjacency-preserving bijections.

## A quotient of five or three vertices

On Brinkmann, rotate simultaneously through the three blocks of seven. On Grünbaum, rotate the inner and outer decagons of GP(10,2) by two steps and extend the permutation to the five added vertices by their neighborhoods. Each action on vertices is free. Suppose first that the base rotation R of prime order p has a lift of order p. Choose sheet labels over one vertex in each R-orbit and propagate them by that lift. The sheet permutation on a directed edge is now constant on its R-orbit. Reversing the directed edge inverts the permutation.

The orbit graph has three vertices and six unoriented edge orbits for Brinkmann, and five vertices and ten edge orbits for Grünbaum. It may have loops or parallel edges. Normalize the sheet labels along a spanning tree of the orbit graph. Four or six arbitrary permutations remain respectively. The residual change of labels is simultaneous conjugation in the symmetric group on the sheets. To remove the pentagons one tests the product along every base pentagon and requires a fixed-point-free permutation. As the original graph has girth five and the projection is locally bijective, that is equivalent to girth at least six.

A deterministic enumeration fixes each successive generator up to the common centralizer of the preceding generators. As soon as the factors of a pentagon word have all been assigned, the enumeration checks the word. Each completed case has a supplied vertex coloring of either the cover or its rotation quotient. Coloring the quotient also colors the cover. Among the 1,680 quartic covers of Grünbaum, 1,679 certificates descend to the quotient. A direct coloring of the 100-vertex cover handles the remaining case.

An independent enumerator reconstructs all 49 or 42 pentagons directly from the base adjacency, uses the opposite order of orbit representatives, and checks connectedness by a search in the actual lifted graph. It rechecks connectedness, every pentagon and the coloring on all lifted edges for each certificate. To check equality of the two enumerated sets, root a tuple of generators at a sheet, label sheets by breadth-first discovery in generator order, encode the relabeled tuple in base d!, and minimize this code over root sheets. Two transitive tuples have the same code precisely when they are simultaneously conjugate. For each of the four ordinary lift families, the sorted codes of the independently enumerated covers agree exactly with the sorted codes of the supplied colorings, with no duplicates. On the six-sheeted Brinkmann family, 135,553 colorings descend to the quotient and 425,486 use the full lift.

## The possible orders of a lifted rotation

On any connected d-sheeted cover the deck group acts freely on a fiber, so its order divides d. A lift of R raised to the p-th power is a deck transformation. When p is coprime to d, one can replace the lift by an appropriate power that still projects to R and has order p. Thus for four sheets over Grünbaum and for five or six sheets over Brinkmann the enumeration handles every lifting of the indicated rotation.

For five sheets over Grünbaum, a lift either has order five or has order 25. Indeed its fifth power lies in a deck group of order one or five. In the latter order-25 case that power generates the full deck group, and the lift generates a cyclic group acting freely and transitively on the 25 points over each vertex of the five-vertex orbit graph.

Use additive gains modulo 25 on this orbit graph. Reducing the gains modulo five recovers the fixed base five-cover. After normalizing along its four tree edges, each of the six chord gains has five lifts of its prescribed residue. At least one residue is nonzero, so the gains generate all of the cyclic group of order 25. Changing the generator while preserving its reduction multiplies all six gains by one of 1, 6, 11, 16, 21. This action is free. Among the 15,625 tuples, 2,585 eliminate the base pentagons. Each of the 517 orbits has a verified three-coloring on 125 vertices. One verifier tests girth by breadth-first search in the 125-vertex graph. The second explicitly sums the gains on all 42 projected base pentagons.

For a connected four-sheeted four-chromatic cover of Grünbaum with girth at least six, the earlier monodromy result requires the full group S₄. This computation rules out every such cover on which any order-five base automorphism lifts. The possible symmetry-breaking covers remain open.

## Six sheets without symmetry

Consider a six-sheeted Brinkmann cover of girth at least six. For each of 21 base pentagons there is an independent set whose deletion leaves just one nonbipartite component, unicyclic with that pentagon as its unique cycle. There are 28 such certified independent sets. If all cycles of the pentagon permutation have even lengths, every lift of its unicyclic component is bipartite. The rest of the complement is also bipartite, so the inverse image of the independent set gives a third color. Girth forces the pentagon permutation to have no fixed points. Of the fixed-point-free partitions of six, the only one with an odd part is 3+3. Hence a four-chromatic example must have monodromy of type (3,3) on each of the 21 pentagons. For the distinguished pentagon this implication also has a Lean proof in QuarticSix.lean, using the explicit coloring construction of QuarticCover.lean.

In particular the permutation sign is even on all 21 pentagons. Their edge-incidence vectors have rank 14 over the two-element field. Normalizing edge labels on a spanning tree leaves 42−21+1=22 signs. Since taking the chord coordinates is injective on the cycle space, the 14 independent equations leave just 256 possible sign assignments. This restriction applies even when no base symmetry lifts. The script quartic-isolated-six.py independently checks independence, the component and cycle structure, and the rank.

## Reproduction

quartic-rotation.py constructs the edge orbits, tree normalization and signed pentagon words. The C++ programs quartic-rotation-search.cpp and quartic-rotation-odd.cpp enumerate the lifted permutations. The latter also tests connectivity on the actual graph when base and sheet orders both equal five. quartic-rotation-replay.cpp independently verifies the certificates and enumerates again. Run a search with arguments giving the rotation data file, output filename, number of sheets, shard index 0 or 1, and number of shards 2. Run the independent verifier with the rotation data file, number of sheets, mode 0, shard index, and decompressed certificate path. Mode 1 repeats the independent enumeration. Run python3 quartic-rotation-setaudit.py to check the four sets class by class and read their SHA-256 digests. The set audit rebuilds the verifier with a C++17 compiler and reads the compressed certificate files directly. The separate cyclic-order-25 programs take the data derived by quartic-cyclic25.py. quartic-cyclic25-replay.py checks every remaining coloring and enumerates all gain assignments independently.

