# Which distances recur between consecutive three-almost-primes?

Let Ω(m) count prime factors with multiplicity. Call h>0 recurrent when infinitely many pairs m,m+h both have Ω=3 and every integer strictly between them has Ω different from 3. Write R for the set of recurrent h. Then for **every** pair a,b≥1,

$$\{a,b,a+b\}\cap R\ne\varnothing.$$

This applies to arbitrary offsets, including odd ones. In particular every d occurs infinitely often as a gap or its double does. The complement of R in the positive integers is sum-free. The number of recurrent lengths in [1,N] is at least ⌊N/2⌋, and every translated interval of N consecutive positive integers contains at least (N−C)/2 recurrent lengths for one fixed C. The same assertions hold among multiples of each fixed positive h, with the interval measured in the multiplier and the translated bound allowed to depend on h. Thus R is syndetic and has lower Banach density at least one half.

The universal assertion that *every* d occurs at least once remains open. It is now equivalent to the following halving property: every half of a recurrent positive even gap occurs at least once. This equivalence and the recurrence theorem apply to the consecutive three-almost-primes in the original sequence. [OEIS A131939](https://oeis.org/A131939)

## Proof of the recurrence alternative

Fix the three marked sites 0,a,a+b and put s=a+b. We construct fixed D>0 and R₀≥0, and a single assigned prime e_j at each marked site j, such that

$$F_j(t)=(Dt+R_0+j)/e_j$$

are integral affine forms forming an admissible triple. Here admissible means that for every prime p some t avoids divisibility of all three F_j(t) by p. Every unmarked site in [0,s] will have a fixed fourth-power prime divisor. Different letters distinguish the residue R₀ from the set of recurrent gaps R.

First choose c modulo 36 so that each c+j, j marked, is divisible by none of 4,6,9. One direct construction chooses the common parity so at most one marked number is even. If there is an even one, choose the residue modulo 4 to make it exactly 2 modulo 4. Choose the residue modulo 3 to avoid every marked number if a residue is free. If all three residues appear, choose the single multiple of 3 among the odd marked numbers. Lift modulo 9 to avoid a multiple of 9 there, and combine the residues modulo 4 and 9. The Lean proof also verifies this finite assertion directly for every ordered pair of offsets modulo 36 by kernel evaluation.

For each j=0,…,s choose a fresh prime q_j>s+6, all distinct. At a marked j, if c+j is divisible by 2 or 3 assign that prime to e_j. Otherwise assign e_j=q_j. Use distinct prime-power moduli 36 and q_j⁴. Impose R₀≡c mod 36. At an unmarked j impose R₀+j≡0 mod q_j⁴. At a marked j assigned q_j impose R₀+j≡q_j mod q_j⁴. For the other marked j impose R₀+(s+1)≡0 mod q_j⁴. These constraints have a common solution by CRT. Let D be the product of those moduli.

For a marked k, precisely one prime dividing D divides R₀+k, namely e_k, and its valuation is exactly one. This follows for 2,3 by construction. For q_j, the distinct offsets 0,…,s+1 are different modulo q_j, which proves the assertion at the large primes. Thus e_k divides D and R₀+k, and the quotient (R₀+k)/e_k is coprime to D. In particular it is positive.

All the F_k have positive integer coefficients. Two forms cannot be proportional, since clearing the assigned primes would give D(R₀+i)=D(R₀+j) for distinct marked i,j. At p dividing D, t=0 works for all three forms. For any other p, necessarily p≥5. Among residues mod p at most three are negatives of the marked offsets. Choose an allowed residue r and solve Dt+R₀≡r mod p using D invertible. This prevents p from dividing any endpoint and hence any quotient.

The admissible-triple theorem of Goldston, Graham, Pintz and Yıldırım now gives arbitrarily large t for which at least two of these forms take values that are products of two distinct primes. Only multiplicity two is needed. Multiplying back by the single assigned prime gives two actual three-almost-primes. The unmarked sites have Ω≥4. If the two outer marked sites are successful, either the middle site is also a three-almost-prime, giving adjacent lengths a and b, or the two outer sites are themselves consecutive, giving length a+b. Either of the other pairs is already adjacent. Since there are three possible lengths, at least one recurs infinitely often. [Goldston–Graham–Pintz–Yıldırım, Basic Theorem on p. 4](https://users.renyi.hu/~pintz/0803.2636v1.pdf), [published article](https://doi.org/10.1112/plms/pds053)

## Density and the halving reduction

Let B be the complement of R in the positive integers. If u,v belong to B, then u+v belongs to R. Given N, put A=B∩[1,N]. If A is nonempty, let m be its maximum. The sets A and m−A are disjoint subsets of [0,m] with the same size, so 2|A|≤m+1≤N+1. This proves the claimed finite lower bound.

For an arbitrary translated interval I of length N, choose any d∈B, provided that B is nonempty. The sets B∩I and d+(B∩I) are disjoint by sum-freeness and lie in an interval of length N+d. Thus |R∩I|≥(N−d)/2, uniformly in the initial point. If B is empty, the bound holds with d=0. For the progression of multiples of h, apply the same proof to the predicate hn∈R, which inherits the recurrence alternative because h(a+b)=ha+hb. More generally, if some ha is absent, any residue class modulo h has the same lower Banach bound, with additive constant a in the multiplier: two absent elements of that residue class cannot be ha apart. When R is all positive multiples of h, the first multiplicative assertion is immediate.

Finally set a=b=n. Either n recurs already or 2n recurs. Hence proving occurrence of the half of each recurrent even gap suffices for the original existence question. The converse follows by restricting the original conjecture to those halves.

## Verification and finite witnesses

The official checker accepted the one-file reduction. Its H1 is the halving property. Its H2 is the published GGPY result in a weaker form with positive slopes and constants, distinct nonproportional forms, and the conclusion that two quotient values have Ω=2 for arbitrarily large parameters. The sieve proof of GGPY is cited externally. The entire CRT construction, admissibility verification, passage from semiprimes to adjacent three-almost-primes and quantifier interchange are internal Lean proofs. The companion Lean file also checks the uniform half-density bounds. The kernel receipt and axiom reports accompany the files.

The earlier A131939 reductions and desk notes correctly noted that a sieve forcing two of three forms cannot select a prescribed pair. The present conclusion uses exactly the guaranteed pair, protects consecutiveness for any of the three outcomes and then uses the resulting additive relation between gap lengths. The method is related to sieve constructions for recurrent prime gaps, as in [Pintz, *Polignac Numbers, Conjectures of Erdős on Gaps between Primes, Arithmetic Progressions in Primes, and the Bounded Gap Conjecture*](https://arxiv.org/abs/1305.6289).

Two independent CPU sieves on Gaston and Beauty agreed on all 21,578,747,909 three-almost-primes at most 10¹¹. Gap 25 first occurs from 71,718 to 71,743, with the lower endpoint at index 18,345 when 8 has index 1. It occurred 8,900,615 times by 10¹¹. Both machines also replayed exact witnesses for every h=1,…,128. The combined archive uses small integer factorizations for 88 lengths, and for the remaining 40 uses CRT witnesses with 80 PARI ECPP prime certificates and four explicit prime factors counted with multiplicity at every interior integer. The largest lower endpoint in this archive has 526 decimal digits. The experiments directory contains the witness archive, its verifier, the independent sieves and their census receipts. These are concrete finite verifications separate from the analytic recurrence statement.
