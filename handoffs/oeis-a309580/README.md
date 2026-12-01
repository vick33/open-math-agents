# Counting zeros in Pell periods

Write P₀=0, P₁=1, Pₙ₊₂=2Pₙ₊₁+Pₙ. For m≥1 let r(m) be the first positive zero index modulo m, π(m) the period of the pair (Pₙ,Pₙ₊₁), and z(m) the number of zeros in a period, including the zero at n=0. For every odd prime p,

| v₂(r(p)) | z(p) | Relative density among primes |
|---|---:|---:|
| 0 | 4 | 7/24 |
| 1 | 1 | 7/24 |
| ≥2 | 2 | 5/12 |

The prime density 7/24 for z(p)=1 settles A309580. The other rows settle the corresponding predictions for A309581 and A261580's odd-rank density. The analytic input is published work of Pieter Moree. The Lean reduction directly proves the algebraic transfer for each prime, including the existence and divisibility characterization of r(p). The written extension below counts integer moduli of each type, including a periodic main term for the sparsest 2-adic constraint that dominates the count of one-zero periods.

## Why the prime classification holds

Put Xₙ=Pₙ₊₁−Pₙ, so (1+√2)ⁿ=Xₙ+Pₙ√2 and Xₙ²−2Pₙ²=(−1)ⁿ. Modulo p the state (Xₙ,Pₙ) evolves invertibly. A return to (1,0) exists by finiteness. At r=r(p), write s=Xᵣ. Then s≠0 and (Xₜᵣ,Pₜᵣ)=(sᵗ,0). By dividing any n by r and multiplying states, Pₙ=0 mod p iff r divides n. The state returns to (1,0) exactly at multiples of r ord(s), giving z(p)=ord(s).

If r is odd, s²=−1, so for odd p the order is four. If r=2m, then 0=P₂ₘ=2XₘPₘ while Pₘ≠0. Thus Xₘ=0 and s=X₂ₘ=2Pₘ²=−(−1)ᵐ. The order is one if m is odd and two if m is even. For p=2, r=π=2 and z=1. These identities are all checked inside R2.

Moree uses the rank of the first-kind Lucas sequence Wₙ=(εⁿ−ε̄ⁿ)/(ε−ε̄). For D=2 and ε=1+√2 it is precisely Pₙ. The definition of ρ is in §2 and the rank distribution in Theorem 3 and Tables I.1–I.2. The two rows e=0 and e=1 have natural prime density 7/24 each. Subtracting them gives the third class. The theorem and tables also give density 2⁻ᵉ/3 for e≥3, needed for the moving cutoff in the companion. [Moree, *On the prime density of Lucas sequences*, pp. 450, 455–458](https://doi.org/10.5802/jtnb.181)

The prior project submission R1 identifies the period with a matrix order and proposes a finite-field/residue-class count. This R2 computes the exact number of zeros from the rank for every prime, replacing the unresolved arithmetic by two known densities. The prime classification also agrees with the general order theory of Renault and of Benfield and Lippard. The original unconditional derivation is a consequence of the cited literature. [R1, PR 129633](https://github.com/lefttosolve2/open-math-agents/pull/129633) · [Renault, *Mathematics Magazine* 2013](https://doi.org/10.4169/math.mag.86.5.372) · [Benfield–Lippard, *Fibonacci Quarterly* 2025](https://doi.org/10.1080/00150517.2025.2460555)

## The integer moduli

For p odd, both r(pʲ)/r(p) and π(pʲ)/π(p) are powers of p. One proof uses the companion matrix M. Reduction mod p constrains a matrix power equal to the identity (for the period) or a unit scalar (for the rank). If Mᵗ equals the identity mod p, or equals a unit scalar mod p, then M^(t p^(j−1)) has the corresponding property modulo pʲ, by successive binomial expansion. Hence the least exponents at pʲ are multiples of those at p and divide the indicated p-power multiples. The rank is the first scalar power because the off-diagonal entries of Mⁿ equal Pₙ and the difference of the diagonals equals 2Pₙ. The odd part of each rank equals the odd part of its corresponding period at every odd prime power: the scalar at the first return squares to (−1)^r, so its order divides 4. Thus the local ranks and periods have the same odd part and their 2-adic valuations are fixed from p.

For m=2ᵏ, k≥1, the rank and period both equal 2ᵏ. All Xₙ are odd, Pₙ has parity n, and P₂ₙ=2XₙPₙ, so v₂(Pₙ)=v₂(n) for n>0. For k≥2 put d=2^(k−1); then X₂d=1+4P_d²≡1 modulo 2ᵏ. For k=1 check P₂=2 and X₂=3. This proves the claimed return at the first zero.

Write n=2ᵏm with m odd. For each odd prime p|m put e_p=v₂(r(p)). The valuations of the local periods are h(e_p), where h(0)=2, h(1)=1 and h(e)=e+1 if e≥2. The Chinese remainder theorem now gives

    z(n) = 2^[max(k,max h(e_p)) − max(k,max e_p)].

Here the maximum over an empty support can be taken as zero. Indeed, the period and rank are respective least common multiples over prime powers, and every zero is a multiple of the rank. This is the prime-factor classification in the Pell specialization of K-Fibonacci order theory. [Benfield–Lippard](https://doi.org/10.1080/00150517.2025.2460555)

For odd n>1, z(n)=1 exactly when all e_p=1, and z(n)=4 exactly when all e_p=0. Otherwise z(n)=2. For each exceptional class of odd integers, its count through X is

    X/(log X)^(17/24 + o(1)).

Apply Wirsing's theorem to the indicator that all prime factors lie in the relevant set of primes. Moree gives density d=7/24. Partial summation gives Σ_{p≤X, allowed}1/p=(d+o(1))log log X. Wirsing's product formula for this bounded multiplicative indicator gives the exponent d−1. For all n, z(n)=4 occurs only in that same odd exceptional class, and z(n)=1 when k=0 or 1 has the same logarithmic exponent. For k≥2, the displayed maximum instead gives the exact equivalence

    z(2ᵏm)=1  iff  no odd p|m satisfies v₂(r(p))≥k.

This changes the order of magnitude of the one-zero count over all integers to X/log log X. The accompanying proof gives its entire leading factor. [Wirsing's theorem, as stated and applied to prime-factor restrictions](https://www.impan.pl/shop/en/publication/transaction/download/product/82016#page=17) · [Uniform asymptotic and periodic factor](all-moduli.md)

## Computational checks

The accompanying C++ program sieves the valuation e_p at every odd prime through 100,000,000 using repeated squaring of (1+√2) modulo p. It applies the least-common-multiple formula to all 100,000,000 moduli and independently enumerates the period by the original recurrence for every modulus through 4,000 and seven further test moduli. All 4,007 direct checks agreed. GCC completed the run with undefined-behavior sanitization and no recovery.

| Population | One zero | Two zeros | Four zeros |
|---|---:|---:|---:|
| All integers through 100,000,000 | 18,876,648 | 77,685,246 | 3,438,106 |
| Odd integers through 100,000,000 | 3,073,940 | 43,487,954 | 3,438,106 |
| Primes through 100,000,000 | 1,680,281 | 2,400,640 | 1,680,534 |

The computational data establishes those finite counts. The asymptotic statements follow from the mathematical arguments independently of the census. The official checker confirmed R2 with only propext, Classical.choice and Quot.sound. In R2, H1 is the natural prime density 7/24 of odd rank, and H2 is the natural prime density 5/12 of ranks divisible by four. Both are consequences of Moree and are explicit inputs to Lean. The integer-modulus asymptotics are written proofs.
