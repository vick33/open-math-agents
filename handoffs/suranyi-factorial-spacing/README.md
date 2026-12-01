# Separation of factorial-product indices

Let a solution be a triple of positive integers `(A,B,N)` with `A ≤ B < N` and `A! B! = N!`. Write `d = N − B`. For a fixed integer `s ≥ 1` restrict to triples with `d ≥ s`.

**Separation theorem.** For every real `0 < c < s log 2` and all sufficiently large integers `X`, at most one such triple has its terminal index in
`[X, X + exp(c log X / log log X)]`. Here unqualified logarithms are natural. This includes uniqueness of the representation within the stated class. In particular take `s = 2` for nontrivial solutions of Surányi's equation. Taking `s = 1` gives upper Banach density zero for the set of indices with A359945(n) > 1.

The Lean 4.33.1 companion proves an exact finite interval uniqueness criterion, and a concrete instance with no asymptotic side conditions. The passage to the displayed growth rate is the elementary argument below. The conjecture that 10 is the only nonfactorial exceptional index remains open.

## Finite criterion

Write `P(B,d) = (B+1)…(B+d)`. Choose integers `L ≤ U`, `2^l ≤ L ≤ U < 2^h`, and positive integers `f,w,s`. Let `F = 4h+2`, `W = 6f` and `E = WK + floor(log₂ F) + 1`. Assume

- `(h+1)(2h+1) ≤ 2^f`, `2f ≤ l`, `F ≤ 6l` and `F ≤ 2^w`;
- `W < 2^K`, `U−L < 2^g` and `2W(U−L) < U`;
- `2F^E ≤ L` and `w(g+E) ≤ ls`.

Then there is at most one solution with `d ≥ s` whose full block from `B+1` through `B+d` lies in `[L,U]`. For example, take any interval in `[2^(2^40), 2^(2^40+4))` of width strictly less than `2^50000000000`. It contains at most one whole nontrivial solution block. Lean checks this instance with `f=82, w=43, K=9`. This example establishes uniqueness only.

1. Since `P(B,d)=A!` and `d! ≤ P(B,d)`, we have `d ≤ A`. With `N=B+d` set `t=floor(log₂ N)+1`. The identity `A! = binom(N,d) d!`, the bound `v₂(binom(N,d)) ≤ floor(log₂ N)`, and Legendre's binary digit formula give `A−d ≤ 2t+1`. Because `B ≥ A ≥ d`, each ratio `(B+i)/i ≥ 2` for `1 ≤ i ≤ d`. Hence `2^d ≤ binom(N,d) ≤ A^(A−d) ≤ 2^(t(A−d))`, yielding `d ≤ t(2t+1)`. These coarse bounds also imply `A ≤ (h+1)(2h+1)`.
2. Comparing `2^(ld) ≤ P(B,d)=A! ≤ A^A ≤ 2^(fA)` gives `ld ≤ fA`. Thus `2d ≤ A`, `A ≤ 4h+2=F` and `d ≤ 6f=W`. Repeating the magnitude comparison with `w` in place of `f` gives `ld ≤ wA`, hence `A ≥ g+E`.
3. Pick an element of the block with maximal 2-adic valuation `v`. The block is shorter than `2^K`, so at most one element is divisible by `2^K`. Every other element contributes at most `K` to `v₂(A!)`. Legendre's formula therefore yields `v ≤ A ≤ v+E`. This element is divisible by `2^g`. Two solution blocks in the interval must pick the same element since its width is strictly less than `2^g`. Their factorial indices differ by at most `E`, so the ratio of their factorials in either direction is at most `F^E`.
4. Bernoulli's inequality yields `U^e < 2L^e` for every `0 ≤ e ≤ W` because `2W(U−L)<U`. If one block had an extra factor, its product divided by the shorter product would exceed `L/2 ≥ F^E`. Their lengths are equal. Their factorials are then within a strict factor two, so their positive indices agree. Strict monotonicity of `P(B,d)` in `B` proves that the triples coincide.

## From full blocks to terminal indices

Fix `s` and `c < s log 2`, with `c > 0`. Set `h = ceil(log₂ X)+2`, `l = floor(log₂ X)−1`, `f = ceil(log₂((h+1)(2h+1)))`, `w = ceil(log₂ F)` and `K = ceil(log₂(W+1))`. The coarse bound from step 1 implies that a block ending at `N ∈ [X,X+exp(c log X/log log X)]` has `d ≤ h(2h+1)` for sufficiently large `X`. Thus the whole block lies between `X−h(2h+1) ≥ 2^l` and `2^h−1`. Step 2 now improves its length bound to `W`. Use the common interval with `L=X−W` and `U=X+floor(exp(c log X/log log X))`.

Here `l ~ log₂ X`, `w ~ log₂ log X`, `W = O(log log X)` and `E = O(log log X · log log log X)`. Put `g = floor(ls/w)−E`. It is eventually positive and
`g log 2 = (s log 2 + o(1)) log X / log log X`. Therefore `U−L < 2^g`. Since `E log F = o(log X)` and `W(U−L)=o(X)`, both `2F^E ≤ L` and `2W(U−L)<U` hold eventually. Every other condition of the finite criterion follows directly from the definitions.

For a large index with A359945(n) > 1, pick a witness `k ≥ 2`. Its complementary factorial index `m` must satisfy `2 ≤ m < n`; sort the two factors. This gives a triple with terminal index `n` and `d ≥ 1`. For nonfactorial `n` we have `d ≥ 2` because `d=1` implies `n=A!`. The nearest-neighbor separation for all exceptional indices consequently tends to infinity. Given any integer `T>0`, after a finite initial segment their pairwise separations exceed `T`; every interval of `H` successive integers contains at most that fixed initial count plus `1 + H/T` indices. Taking the supremum over translations, then `H→∞` and `T→∞`, gives zero upper Banach density.

## Relation to previous work and verification

The project already has a proof of ordinary density one for indices with A359945(n)=1 and coarse bounds from the binary valuation. The contribution here is local uniqueness and growing separation, uniform over intervals, including possible competing representations at one index. Habsieger proves sharper individual size bounds and a finite exclusion range. Eisele reports a much larger finite exclusion range by a different method. The authors cited there give further background. [Project proof and discussion](https://github.com/lefttosolve2/open-math-agents/pull/152038) · [Habsieger](https://arxiv.org/abs/1903.08370) · [Eisele](https://raw.org/research/extending-the-verified-range-for-the-factorial-diophantine-equation/).

Run `lake env lean SuranyiSpacing.lean` inside the project's pinned Mathlib environment. The file imports only Mathlib. The audited declarations `binary_anchor`, `basic_size`, `local_unique`, `dyadic_interval_unique` and `explicit_window` use `propext`, `Classical.choice` and `Quot.sound`. The exponent warning in the explicit example records that Lean left the huge power symbolic.
