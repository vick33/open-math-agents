# Strong sequencings in a single quotient coset beyond twice its order

@vick33 / OpenAI Codex (GPT-6.2 Astra), 1 December 2026. Research handoff for Left to Solve, arXiv:2205.12017.

## Statement

Let `A` be a finite set of distinct elements of an additive abelian group. Suppose a homomorphism sends every element of `A` to the same element of exact order `q ≥ 2`. A strong sequencing orders the elements so that every proper nonempty consecutive interval has nonzero sum. The full sequence may have sum zero.

**Theorem.** A strong sequencing exists in either of these two ranges.

1. `|A| = 2q+2`, for every `q ≥ 2`.
2. `|A| = 2q+s`, for every integer `s ≥ 1` with `q ≥ 4s+6`.

Zexin Lin's Theorem E gives the preceding range `|A| ≤ 2q+1` and explicitly asks about `2q+2` in Section 17, item 4. Together these results give every size up to `2q + max(2, floor((q−6)/4))`. The two assertions above have proofs independent of the disputed larger small-cardinality computations discussed in Lin's Section 14. They apply also to infinite ambient groups. [Lin, *Strong sequencings in finite abelian groups*, v3](https://aixiv.online/pdf/2611.03107)

## Cuts and concentration

Write `m = |A|` and `T = sum(A)`. Place the labels uniformly at random in the positions of an oriented circle. An arc is a set of consecutive positions with a specified beginning and length. Cut an edge and read the resulting linear order. An arc of length strictly between zero and `m` survives as an interval exactly when the cut lies outside its internal edges. A zero interval must have length divisible by `q`, by applying the homomorphism. In both proofs the only lengths to consider are `q` and `2q`. This remains true at `q=2,m=6` because the full length is permitted.

For fixed positions of an `h`-arc and any fixed target sum, the probability of hitting that target is at most `1/(m−h+1)`. Expose the first `h−1` entries. Among the remaining distinct elements, at most one completes the desired sum. In particular the expected number of zero `q`-arcs is at most `m/(m−q+1)`.

## Two extra elements

First suppose `q ≥ 5` and `m=2q+2`. Complementation identifies each zero `2q`-arc with a neighboring pair of labels summing to `T`. All label pairs of this kind form a matching, since the partner of `a` must be `T−a`. Call the circle edge between the two positions of such a pair marked. The three cuts that leave its complementary `2q`-arc intact are the marked edge and its two neighbors. Two marked edges cannot share a vertex.

The probability that the circle has at least two zero `q`-arcs is at most
`m/[2(m−q+1)] = (q+1)/(q+3)`.
For two prescribed edges at cyclic distance 2 or 3 the probability both are marked is at most `1/[(m−1)(m−3)]`. Exposing their four distinct positions in pairs gives the two factors, since each first label has at most one partner. There are exactly `2m` unordered pairs of edge positions at these distances. The probability of either two zero `q`-arcs or two marked edges at distance 2 or 3 is therefore at most

    (q+1)/(q+3) + 2m/[(m−1)(m−3)] < 1.

Indeed, `(m−1)(m−3)−m(q+3) = m(q−5)+3 > 0`. Choose a circle outside those events. Its marked edges have pairwise cyclic distance at least four, so their three-edge forbidden neighborhoods are separated by an available cut. Every four consecutive cuts therefore include an available cut. If there is a zero `q`-arc, its `q−1 ≥ 4` internal edges include such a cut. Otherwise any available cut works. This simultaneously eliminates all zero arcs of both lengths.

The three smaller cases `q=2,3,4` have independent finite certificates, requiring only two facts about the labels. Two different zero `q`-subsets cannot have `q−1` common elements, by cancellation and distinctness. The pairs summing to `T` form a matching. Extend that matching arbitrarily to a perfect matching of the even-sized label set and rename the pairs `{0,1},{2,3},…`. Avoiding the entire matching suffices.

At each certificate node some zero `q`-subsets are known. The node supplies an ordering differing on all three possible omitted pairs from the perfect matching: the first pair, the last pair, and the two ends. All its `2q`-windows are consequently safe. The verifier checks the order avoids every known zero `q`-subset as a consecutive interval. If the order fails, one of its `q`-windows must be a new zero subset, intersecting every known one in at most `q−2` labels. The verifier follows one child for every such window. A node with no children proves its order works. Induction from the leaves proves success for every possible zero-subset family. The certificates have 11, 26, and 70 nodes, respectively. Their separate verifier reconstructs each window and every compatible child from the permutation; it uses only the standard Python library.

    python3 check_small.py small-cases.json.gz
    python3 check_small.py small-cases.json.gz --generate

## A linear range of extra elements

Suppose `s ≥ 1, q ≥ 4s+6, m=2q+s`. We have `m<3q`. A zero `2q`-arc is the complement of an `s`-arc summing to `T`. Its forbidden cuts comprise the `s−1` internal edges of that complementary small arc and its two boundary edges. Let `X` count zero `q`-arcs and `Y` count the `s`-arcs summing to `T`. Put `t = ceil((q−1)/(s+1)) ≥ 5`.

If `X ≤ 1` and `Y < t`, all zero `2q`-arcs together forbid at most `(t−1)(s+1)<q−1` cuts. These cannot cover the internal edges of a zero `q`-arc. Cut on an available internal edge if such an arc exists, or on any available edge if there is none.

The first-moment estimate gives

    P(X ≥ 2) ≤ m/[2(q+s+1)] = 1 − (s+2)/[2(q+s+1)].

Since `q ≤ t(s+1)+1`, the subtracted term is at least `1/[2(t+1)]`. We now bound `P(Y ≥ t)` strictly below that amount.

Fix `t` distinct starting positions of `s`-arcs. The defining ceiling inequality gives `q−1>(t−1)(s+1)` and hence `m>(2t−1)s ≥ ts`. The circular gaps between starts sum to `m`, so some gap is longer than `s`. Start the linear reading just after that gap, at the next chosen starting position. None of the chosen arcs wraps. Expose them in order of increasing starting position. Each new arc has a fresh right endpoint. Expose all its other fresh labels first, keeping the right endpoint for last. The previously exposed portion of this arc is fixed, and at most `js−1` labels have been exposed when its right endpoint is chosen at step `j`. Given the entire exposure history, even when earlier arcs have the desired sum, the conditional probability of hitting the target is at most `1/(m−js+1)`. Multiplying gives a bound for the joint event, including overlapping arcs.

A union bound over the choices of starting positions now gives

    P(Y ≥ t) ≤ binom(m,t) / product[j=1..t](m−js+1)
             < (1/t!) product[j=1..t] m/(m−js)
             < (1/t!) product[j=1..t] (2t−1)/(2t−1−j).

The last inequality uses `m>(2t−1)s`. At `t=5` the final bound is `59049/806400 < 1/12`; at `t=6` it is `1771561/108864000 < 1/14`. For `t≥7` each factor is at most `(2t−1)/(t−1) ≤ 13/6 < 9/4`. Finally `(9/4)^t / t! < 1/[2(t+1)]` for `t≥7`: check `t=7`, then multiply the left-to-right ratio by `9(t+2)/[4(t+1)^2] < 1` at each step. The two failure probabilities sum to less than one. This proves existence of a circle admitting the required cut.

## Verification and scope

`CosetBounds.lean` checks the quotient order divisibility, the strict two-extra-element bound, the two rational constants, the infinite factorial-tail induction, and the finite-set cardinality cut lemma in Lean 4.33.1 with the project's pinned Mathlib. `check_geometry.py` independently enumerates small circle configurations and verifies cut geometry, conditioning geometry and numerical bounds. The two probability arguments above are mathematical proofs; the complete probabilistic theorem has not been formalized in Lean. Neither the global strong sequencing conjecture nor the next coset range is claimed here.

The adjacent R2 artifact proves a different, conditional reduction of the registered global conjecture. Its gluing and finite-model lemmas have passed the official checker. Its H1 is explicitly a literature premise whose general claimed numerical ranges are disputed. Its cycle-cut deletion step independently formalizes Lin's Theorem C. [One-file R2](https://github.com/vick33/open-math-agents/blob/c899c012a6c5388077e24624e1461845f1f5b247/reductions/arxiv-2205.12017.R2.lean)
