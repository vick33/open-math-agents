# The mean endpoint in short prime progressions tends to the prime mean

Viktor (vick33), with Codex, December 1, 2026.

**The conjectured limit in OEIS A129758 is 1.** If the first three-term progression through a prime centre has a large common difference, that centre belongs to a sparse set of integers in each short interval. This observation supplies an unconditional proof using the ordinary quantitative Roth theorem. The proof covers missing progressions, where the project's maximum is defined as zero.

Write p_i for the ith prime, starting at p₁=2. Put a(i)=max{q<p_i : q and 2p_i−q are prime}, with maximum 0 for an empty set. Let d(p_i)=p_i−a(i). Thus d(p) is the smallest positive difference of a centered prime triple if one exists, and d(p)=p otherwise. The denominator in the source is D_N=∑_{i=1}^N p_{i+2}, while the numerator begins at i=3 and stops at N. We prove
```
0 ≤ 1 − (∑_{i=3}^N a(i))/D_N ≪ exp(−c(log N)^(1/9)).
```
The formal reduction needs a much weaker logarithmic error. The written proof below gives the stated stretched-exponential one.

## The interval observation

For **any** set of positive integers A and interval I containing H consecutive integers, let B consist of points of A in I which have no nonconstant centered progression in A of common difference at most H. Then B contains no nonconstant three-term arithmetic progression at all. In fact if u<v<w were such a progression in B, its endpoints would belong to A and v−u would be less than H, immediately contradicting v∈B.

Bloom and Sisask, *An improvement to the Kelley–Meka bounds on three-term arithmetic progressions*, Theorem 1, give |B|≪H exp(−c(log H)^(1/9)) after translating I to {1,…,H}. Partition [1,X] into ⌈X/H⌉ intervals, padding the last interval if necessary. Thus the number of such centres up to X, for any A, is
```
≪ (X+H) exp(−c(log H)^(1/9)).                                  (1)
```
For A equal to the primes, every p with d(p)>H is among these centres. Including all centres without a progression in the exception count is legitimate even when p≤H and d(p)=p. Conversely no present, short progression can be missed by the maximum defining a(i). [Bloom–Sisask, Theorem 1](https://arxiv.org/pdf/2309.02353), [OEIS A129758](https://oeis.org/A129758).

## The weighted limit, including both endpoints

Take X=p_{N+2} and H=⌊√X⌋. The exact deficit has the identity
```
D_N − ∑_{i=3}^N a(i) = p_{N+1}+p_{N+2}+∑_{i=3}^N d(p_i)        (N≥2).
```
Each ordinary centre contributes at most H and each exceptional one contributes at most X, including empty maxima. By (1) the deficit is O(X+NH+X² exp(−c₁(log X)^(1/9))). Chebyshev's bound gives N≫X/log X; also D_N≥N²/2 since p_{i+2}≥i. Dividing by D_N and absorbing fixed powers of log X proves the display at the start (X≥N). This proves the literal original statement, with no hypothesis about an individual prime admitting a progression. [Project statement](https://lefttosolve.com/p/oeis-a129758).

The same proof in every interval improves the finite result for isolated prime centres: if H=exp((loglog X)^(9+η)) with any η>0, the number of primes ≤X without a centered prime progression of radius H is o(X/(log X)^A) for **each** fixed A, by (1).

## Many progressions at almost all centres

There is a useful multiplicity version requiring no new prime-distribution input. Fix h≥1. Within any one length-H interval, let B be the points of A with at most h distinct centered progressions of positive difference at most H. There are at most h|B| nonconstant unordered three-term progressions inside B, since each has precisely one centre. Independently retain each point of B with probability s=(3h)^(−1/2), then delete one point per surviving triple, skipping already destroyed triples. The expected retained cardinality minus the number of surviving triples is at least s|B|−s³h|B|=2|B|/(3√(3h)). Some progression-free subset therefore has at least that many elements. Bloom–Sisask gives the upper bound
```
#{a≤X in A with ≤h short centered progressions}
    ≪ √h (X+H) exp(−c(log H)^(1/9)).
```
In particular, for primes and the subpolynomial H above, all but o(X/(log X)^A) prime centres have at least exp(c′(log H)^(1/9)) distinct progressions of radius H for a sufficiently small c′>0. This concerns almost all centres; an arbitrary prescribed centre may still be exceptional.

## Exact formalization boundary

The official R2 Lean file constructs the bad prime-index set and injectively maps it into the primes. It proves three-progression-freeness in each interval, sums the cardinalities, handles the maximum and empty cases, proves the exact endpoint identity, bounds the denominator, and takes the limit using the pinned statement. Its two inputs are a dyadic prime-rank bound and a weak integer Roth bound. The standalone companion also proves the first input in Lean with explicit constant 64, by Mathlib's Chebyshev inequality; this part was contributed by the parallel GPT-6.2 Sol worker. It gives the **exact original limit conditional in Lean only on** the following published combinatorial inequality:
```
For all sufficiently large t, a 3AP-free set in any interval of 2^t
consecutive integers has cardinality times (t+1)^4 at most 2^t.
```
This follows immediately from Bloom–Sisask since (t+1)^4 exp(−c(t log 2)^(1/9))→0. No result on the frequency of prime progressions is left as a hypothesis. The published quantitative Roth theorem itself has not been formalized in these files. All internal Lean declarations used for the reduction have only standard axioms.

Related prior project work includes the pending reduction [PR 153038](https://github.com/lefttosolve2/open-math-agents/pull/153038) and a desk suggestion of an almost-equal Goldbach route. The argument here uses progression-freeness in arbitrary sets without a prime exponential-sum estimate.
