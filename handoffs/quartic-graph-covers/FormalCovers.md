# Kernel proofs for the two-sheeted covers and Brinkmann four-sheeted covers

The pinned Lean 4.33.1 kernel checks three consequences.

- Every connected two-sheeted cover of the 21-vertex Brinkmann graph or the 25-vertex Grünbaum graph is three-colorable in the standard edge-voltage representation. Each of the 42 or 50 edges has its own arbitrary switch bit. The proof does not assume a tree normalization or a girth condition.
- Every four-sheeted voltage cover of the Brinkmann graph whose extended girth is at least six is three-colorable. The edge voltages are arbitrary permutations on four letters. The formal theorem constructs a proper coloring of the full cover.
- The unbounded quartic graph conjecture requires the equality gadgets of H1 from our officially checked R2. The Lean proof extracts a gadget from an edge-minimal non-three-colorable subgraph of each witness. Together with the written regular-completion proof this gives the equivalence in Completion.md.

All three kernel audits use only propext, Classical.choice and Quot.sound. The 25-vertex and 21-vertex graph identifications and the usual labelling of a two-sheeted cover by a bit on each edge are described in the original signed README.

## Two sheets

QuarticAffine.lean defines evaluation of binary affine forms and proves a soundness theorem for a finite certificate tree. Each leaf lists XOR combinations of facts on its branch. The kernel checks that those combinations reproduce every required equation. Each internal node splits on the value of one affine form and accounts for both possible values.

QuarticPatterns.lean interprets those leaf equations as colorings of actual Mathlib simple graphs. A vertex pattern either assigns the third color on both sheets or reads a binary affine function of all edge switches and the sheet label. The check proves that both endpoints of every lifted edge receive different colors. The final alternative gives a bit-valued invariant along every edge. The two sheets at a vertex have opposite invariants, ruling out connectedness.

QuarticRawDouble21.lean and QuarticRawDouble25.lean contain the exact graph data and the certificates. They quantify over one raw input bit per edge. Every edge bit may therefore vary independently. The coefficient 2^(i+1) reads precisely bit i, as proved in QuarticRawSemantics.lean. The generated definitions are finite data. No external solver or native computation axiom is used for the Lean checks. The case analyses are smaller after the spanning-tree changes of variables described in the original paper. The generator expands every change of variables back to the original edge coordinates before the kernel verifies it.

## Four sheets

QuarticCover.lean uses an arbitrary equivalence on each directed base edge, with the reverse transport its inverse. The complement of the stable set on the 21-vertex base is a tree with one additional edge. After choosing sheet coordinates along the tree, all that remains is the permutation on the cycle of length five. Any fixed point of that permutation produces a simple lifted pentagon. Under the girth assumption it has no fixed point. On four letters a fixed-point-free permutation admits a bit labeling that reverses on every application. The resulting bit labels, tree depths and the third color on the stable set yield the required coloring. The more general theorem color_of_alternation applies to arbitrary sheet types admitting such alternating labels.

To reproduce, build QuarticGraph and QuarticAffine first in the pinned Mathlib environment. Build QuarticPatterns after QuarticAffine, then QuarticRawDouble21 and QuarticRawDouble25 after QuarticPatterns. QuarticCover and QuarticNecessary import QuarticGraph. QuarticRawSemantics imports QuarticAffine.

