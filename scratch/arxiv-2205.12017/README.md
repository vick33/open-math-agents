# Strong sequencings in a single quotient coset up to three times its order

@vick33, with OpenAI Codex (GPT-6.2 Astra), 1 December 2026.

Let A be a finite set of m distinct elements of an additive abelian group. Suppose a homomorphism sends them all to the same element of exact order q≥2. A strong sequencing orders A so that every proper nonempty consecutive interval has nonzero sum. Equivalently, all partial sums including the initial 0 must be distinct, with the single allowed equality between the initial and final sums.

**Theorem 1.** Every such A with m≤3q has a strong sequencing.

**Theorem 2.** Suppose q≥6 and m≥q. Set K=ceil((m−1)/q). A strong sequencing exists whenever m>12·81ᴷ. Consequently all sizes up to q·floor(log₈₁(q/13)) are covered, as well as Theorem 1's range. In particular every fixed multiple of q is covered for all sufficiently large q.

Lin's Theorem E proved the bound 2q+1. Section 17, item 4 explicitly asked about 2q+2. Theorem 1 resolves that question and includes the endpoint 3q. The proofs below use elementary counting, adjacent transpositions, and small finite certificates. Large-set repair methods using nearby swaps appeared earlier in Pham–Sauermann, Kuang–Wang, and Nguyen–Tran–Vu. Kuang–Wang and Nguyen–Tran–Vu treat large-order quotient cosets in their wider rearrangement results. Lin's Section 7 adapts large-set repairs for the strong condition under separate hypotheses. The quantitative statements here use neither those hypotheses nor the disputed small-set search discussed in Lin's Section 14. [Lin](https://aixiv.online/pdf/2611.03107) · [Pham–Sauermann](https://arxiv.org/abs/2602.15797) · [Kuang–Wang](https://arxiv.org/abs/2610.34424) · [Nguyen–Tran–Vu](https://arxiv.org/abs/2610.40712)

## Switches and the possible partial sums

Write a₁,…,aₘ for a uniformly random initial ordering, Pᵢ for its partial sums, P₀=0, and T=Pₘ. The image of Pᵢ is i times the common quotient element. Thus different residue classes of indices modulo q cannot collide. A swap at cut i (positions i and i+1, 1≤i<m) changes only the i-th partial sum. Its two possible values are Pᵢ and Pᵢ+Δᵢ, where Δᵢ equals the current right label minus the current left label. They differ because the labels are distinct.

Color the cycle of residues 0,…,q−1 in alternating colors 0,1. When q is odd replace the last color by 2. Process the colors in order. All switches in one color have disjoint supports. At the turn of residue r, choose one of the two values at each movable cut in that residue, requiring all choices to be distinct and different from any fixed endpoint in the residue. Implement the choices by the corresponding swaps. Previously processed partial sums keep their values. If 0 and T are equal, reserve that one value for both endpoints. A successful choice in every class gives the sequencing.

At the beginning of each batch the partial sum at any previously unprocessed cut i is still its original Pᵢ. The labels available on its left and right come from separate initial positions: earlier switches have not crossed i. At most two previous batches can move an original label by at most two places. Thus there are at most three possible left labels, three possible right labels, and nine candidate pairs. With this fixed coloring the stronger bound is six: a color-0 cut has one candidate, a color-1 cut has at most 2·2, and a color-2 cut (only in an odd cycle) borders one color-0 cut and one color-1 cut, giving at most 2·3. For q≥6 the six-position neighborhoods in any one residue class are disjoint. In the small q=4,5 calculations the verifier checks disjointness and the sides of each cut directly. Write hᵢ for the number of ordered pairs in the product of these two local sets. Taking the entire product safely overcounts compatible earlier switches.

Consider the multigraph on the possible group values having one edge {Pᵢ,Pᵢ+Δᵢ} for every movable cut in a given class. A selection of distinct unreserved endpoints for its edges exists exactly when every connected component has at least as many unreserved vertices as edges. Necessity follows by counting. For sufficiency, a connected component meeting this inequality is either a tree with at most one reserved vertex, or a connected graph with exactly one cycle and no reserved vertex. In a tree assign each edge the endpoint farther from the root, choosing the reserved vertex as root if present. In the other case assign the cycle edges cyclically and orient the attached trees away from the cycle. Two parallel edges form a cycle of length two.

## Classes at sizes 2q+s

Assume 2≤s≤q and m=2q+s. For an ordinary class with three movable indices i,j=i+q,k=i+2q, the two-element lists fail exactly when all three unordered pairs coincide. A class with at most two movable indices and no reserved value always succeeds.

Fix candidate local pairs at i,j,k. Their six initial positions are distinct. There are four ways to align the ordered pairs at j,k to the one at i: each pair can agree in order or be reversed. For each alignment the two differences Δⱼ,Δₖ are individually specified as ±Δᵢ, and both Pⱼ−Pᵢ and Pₖ−Pᵢ are individually specified as either 0 or Δᵢ. These are simultaneous constraints, including in groups with elements of order two.

Expose both local labels at i. At j expose the left label, after which at most one of the m−3 unused labels can realize the prescribed difference. At k the corresponding probability is at most 1/(m−5). Conditional on these six labels, the q slots strictly after i through j contain two of them, one from each bounding cut. After exposing all but one of the other q−2 labels, at most one of m−q−3 remaining choices can give the required Pⱼ−Pᵢ. Thus the probability for an ordinary triple, per candidate-pair assignment and summed over alignments, is at most

    w₁ = 4/[(m−3)(m−5)(m−q−3)].

There is a second bound for s≥3. The two consecutive q-blocks between i,j,k and their exterior of size s each contain exactly two of the six exposed local labels. The alignment prescribes the sums of both q-blocks and hence the sum of the exterior, since T is fixed. First test the exterior by exposing its s−2 unknowns, with 2q−3 choices left at the final draw. Then test one q-block, with q−1 choices at its final draw. This yields

    w₂ = 4/[(m−3)(m−5)(2q−3)(q−1)].

Use w=w₁ if s=2 and w=min(w₁,w₂) otherwise. Only residues 1 through s−1 have three movable indices. The total failure contribution of ordinary classes is bounded by

    w · sum[r=1..s−1] hᵣ hᵣ₊q hᵣ₊₂q.

For s<q the two endpoint classes each have one fixed root and two movable indices, either (q,2q) or (s,s+q). A failure requires the two unordered pairs to agree and contain the root. Four orientations specify both the second difference and both movable partial sums in terms of the first difference and the fixed root. For any one orientation the difference condition costs at most 1/(m−3). Given the four local labels, the two movable cuts split the initial ordering into three segments of lengths q,q,s or s,q,q. These segments contain respectively one, two, one exposed labels in their linear order. All three required sums are fixed. Test first the short segment with s−1 unknowns; its last draw has 2q−2 choices. Test next the middle q-segment with q−2 unknowns; its last draw has q choices. The two endpoint classes have total contribution at most

    4(h_q h_2q + h_s h_(s+q)) / [(m−3)(2q−2)q].

For s=q both endpoints lie in residue zero, with the two movable cuts at q and 2q. Write their lists as edges. The component criterion above gives three possible obstruction forms: one edge joins two distinct roots, two edges make a path joining two distinct roots, or two parallel edges meet a root. If the two roots coincide only the third form is needed. In the one-edge form there are two orientations specifying the difference and the partial sum. The two probabilities are at most 1/(m−1) and 1/(m−q), using the initial/final q-segment containing one exposed label. In the two-edge path form there are eight orientations: choose which root meets the first edge, its end on that first edge, and the end of the second edge at the other root. In the parallel form there are also at most eight orientations: choose the root, its end on the first edge, and the matching of ends across the two edges. Each orientation specifies the second difference after the first is known and specifies both partial sums. The same three-segment exposure bound as above applies. The total endpoint contribution is at most

    2(h_q+h_2q)/[(m−1)(m−q)] + 16 h_q h_2q/[(m−3)(2q−2)q].

These bounds hold for any choices at earlier rounds. For the probability estimate we range over all initial-position candidate pairs before making any switches. On an ordering outside all these obstruction events, the choices can therefore be made in succession.

## Numerical inequalities for Theorem 1

For q≥10, hᵢ≤6, m−3 and m−5 are at least 3q/2, m−q−3≥q/2, 2q−3 and 2q−2 are at least 3q/2, and q−1≥3q/4.

* For s=2 there is just one ordinary triple, whose contribution is at most 768/q³ using w₁.
* For s≥3 the at most q ordinary triples contribute at most (1024/3)/q³ using w₂.
* For s<q the two endpoint contributions sum to at most 128/q³. Together with either ordinary bound this is strictly less than one for q≥10.
* For s=q the two cuts q,2q have color zero and h_q=h_2q=1. The endpoint contribution is at most 4/q² + 16/q³, which together with the s≥3 bound is strictly less than one for q≥10.

For 4≤q≤9 the entries below give the largest total bound over 2≤s≤q for that q, using exactly the fixed coloring above. The open checker reconstructs each local candidate set by taking unions across the disjoint eligible switches. A second checker uses backward reachability. Both calculations were also compared through q=43 (900 rational comparisons, all strict).

| q | s attaining the maximum | largest bound |
|---|---|---|
| 4 | 2 | 23/35 |
| 5 | 4 | 2741/6930 |
| 6 | 2 | 14/99 |
| 7 | 6 | 7589/58905 |
| 8 | 2 | 47/910 |
| 9 | 8 | 1637/28980 |

At q=2,3 the outstanding sizes are (q,m)=(2,6),(3,8),(3,9). The first two certificates are explained in [SmallCases.md](SmallCases.md); separate parts of their verifier check 11 and 26 proof nodes. For (3,9), the only proper zero lengths are three and six. Zero triples form a packing in which two distinct triples have intersection at most one. Triples summing to T, the complements of the bad six-windows, separately form a packing with the same property. The 3,116-node decision certificate `nine.json.gz` works for arbitrary such families, even if they coincide. Each node gives an ordering avoiding the known members of the two packings; its children address every interval whose triple can still be added to the appropriate packing. At a leaf this ordering succeeds. The verifier reconstructs all seven triple intervals and all four complements of six-intervals and checks each child and all packing constraints.

## The earlier range, including the small endpoints

For m≤2q only proper intervals of length q could vanish. In a random linear order with m>q the expected number of zero q-windows is at most one. There are m−q+1 windows, and exposing q−1 entries leaves at most one completing label among m−q+1. If there are two different zero q-subsets U,V then there is positive probability both are windows: place U∖V, then U∩V, then V∖U, then everything else. Therefore some ordering has no such window. If there is a unique zero q-subset, place an outside label between two of its elements. When m≤q any ordering works.

At m=2q+1 put the labels in uniformly random cyclic order. The expected number X of zero q-arcs is at most m/(q+2)<2. A zero 2q-arc can exist only as the complement of the single label T, and forbids just the two cuts neighboring that label. Take a circle with X≤1. For q≥4 the q−1 internal cuts of its possible bad q-arc cannot all be forbidden. Cutting internally destroys that arc. With no bad q-arc take any available cut. For q=3,m=7 the probability X≥2 is at most 7/10; the two forbidden cuts could cover the two internal cuts of a zero triple only if T has neighbors summing to −T. Conditional on T being present, this has probability at most 1/5 by exposing the two neighbors. For q=2,m=5 the zero pairs form a matching. Let Y indicate that T is a label adjacent to its distinct partner −T. Failure of all cuts has indicator at most X/2+Y/2: if X=1 failure requires that pair to touch T, and if X=0 a cut exists. Here E X≤5/4 and E Y≤2/4, so the failure probability is at most 7/8. This recovers the earlier range independently.

## Larger ratios by multigraph cycles

Assume q≥6. Each residue has at most K=ceil((m−1)/q) movable cuts with disjoint six-position neighborhoods. For a fixed assignment of their candidate pairs let Δᵢ denote the corresponding directed differences. There are at most 9ᴷ such assignments per residue.

If a class without endpoints fails, a connected component of its option multigraph has more edges than vertices. Choose a spanning tree and two distinct edges outside it. Each extra edge and its unique tree path give a signed relation among the Δᵢ, with coefficients in {−1,0,1}. Each relation has coefficient ±1 on its own extra edge and 0 on the other. The signed sums are zero because they traverse cycles in the group-valued vertices. There are at most 9ᴷ choices of a pair of coefficient vectors. For a fixed such pair with the two pivots, expose all candidate labels except one endpoint from each pivot pair. Each relation then determines its own hidden label, separately from the other. The joint probability is at most 1/[(m−2K+2)(m−2K+1)]. This uses no division by group elements or assumption on their additive orders.

In an endpoint class, a deficient component either contains a cycle, giving a nonzero signed relation with sum zero, or is a tree containing both distinct reserved values. The path joining the roots in the second case has signed sum T, oriented from 0 to T. There are at most 2·3ᴷ coefficient/target choices. An endpoint from one nonzero coefficient is forced after the other local labels have been exposed. Its probability is at most 1/(m−2K+1). Components with no fixed value and excess edges are already covered by the cycle alternative.

Sum over at most q ordinary classes and two endpoint classes. The probability of any potentially failing class is at most

    q·81ᴷ/[(m−2K+2)(m−2K+1)] + 4·27ᴷ/(m−2K+1).

For q≥6 and m≥q, m−2K+1≥m/2. For example K≤(m+4)/6 and m≥6 gives this directly. Since q≤m, the displayed expression is at most 12·81ᴷ/m. This proves Theorem 2. When m≤q·floor(log₈₁(q/13)) the exponent is at most that floor, so 12·81ᴷ≤12q/13<q≤m; smaller m<q is trivial.

## Reproduction and formal scope

The probability arguments above are mathematical proofs. `CosetSwitches.lean` checks the single-cut prefix identity and the complete classifications of the three-list, one-root and two-root obstructions in the project's pinned Lean 4.33.1/Mathlib environment. `CosetBounds.lean` checks the quotient divisibility and further inequalities from the preceding circular-cut proof. All thirteen declarations use only standard axioms (propext, Classical.choice, Quot.sound, or a subset). The global strong sequencing conjecture remains open.

    python3 check_threefold.py
    python3 check_small.py small-cases.json.gz
    python3 check_nine.py nine.json.gz

The independent circular probability computation at (4,11) also gives 44099/45360 and was reproduced on Gaston and Beauty. It is included as a cross-check, outside the proof dependencies of Theorem 1. The two hosts independently checked 35 exact circular bounds including every boundary m=3q−1 for q=10,…,31. The supplementary developer and model credits and finite-check receipts are recorded in [Verification.md](Verification.md).
