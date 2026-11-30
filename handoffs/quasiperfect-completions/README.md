# Quasiperfect numbers with a prescribed cofactor

Viktor Vincze (@vick33) with Codex, 30 November 2026.

Suppose N=m p^a q^b is quasiperfect, where m is positive, p<q are odd primes, a,b>0, and the two prime powers are complete factors of N, so gcd(m,pq)=1. Then

    N ≤ 4128 m^9.

The theorem applies to any choice of two distinct odd prime factors and directly uses the project's definition σ(N)=2N+1. The accompanying Lean files also prove that every quasiperfect number admits such a decomposition. Thus for each fixed m there is an explicit finite interval to search, even if neither prime nor either exponent is known. Existence for unrestricted m remains open. The bound was chosen to keep the arithmetic explicit.

## One remaining prime

Write s=σ(m) and X=p^a. Multiplicativity and the geometric sum give the exact equivalence

    σ(mX)=2mX+1  iff  X[ps−2m(p−1)]=s+p−1.

The bracket is a positive integer in a quasiperfect completion. Modulo p it is 2m. Therefore for an odd p coprime to m its p-adic valuation vanishes, and a=v_p(s+p−1). In particular there is at most one exponent for a given pair (m,p). Every proper unitary cofactor is deficient, since σ(n)≥n+1 for n>1. Applying this observation to mp^a also gives p<2m and p^a<4m.

## Two remaining primes

Put X=p^a, Y=q^b, d=(p−1)(q−1), and A=spq−2md. The exact geometric identity is

    s(pX−1)(qY−1)=(2mXY+1)d.

It implies that A, U=AX−sq and V=AY−sp are positive integers. For example YU=s(pX−1)+d. The identity factors as

    UV=d(A+2ms).

For fixed m,p,q, enumerate divisors U of this positive integer, set V=d(A+2ms)/U, and test whether X=(U+sq)/A and Y=(V+sp)/A are the required prime powers. Both orientations of a divisor pair matter.

The inequality A>0 and s<2m give p<4m. Let A₁=ps−2m(p−1). It cannot vanish because p is an odd prime coprime to m. If A₁>0, deficiency of mX gives A₁X<s. The one-prime bound for Y, applied to mX, now yields N<16m⁴. If A₁<0, then A>0 gives q<2m(p−1)≤8m². Using U,V≤UV, the identity for UV implies

    XY ≤ d(1+2ms)(1+sp+sq)+(sp)(sq).

Indeed expand A²XY=(U+sq)(V+sp), use the product bound for each linear term, and use A≥1 when dividing by A². With s<2m, p<4m and q<8m², the first term is at most 4000m⁸ and the second at most 128m⁵. This gives the stated bound in both cases.

## Scope and reproducibility

Dickson's finiteness for fixed numbers of prime factors and its effective interpretation by Pomerance predate this work. Hagis and Cohen summarize these results and the classical odd-square and deficiency constraints. Toyohara also uses multilinear elimination of unknown exponents. The contribution here is a kernel-checked explicit polynomial in a fixed cofactor, together with the exact exponent reconstruction and finite search equivalence. [Hagis and Cohen, 1982](https://doi.org/10.1017/S1446788700018401) · [Toyohara, 2026, preprint](https://arxiv.org/abs/2608.02066)

The 2025 nonexistence preprint infers a lower bound of 2.9 for N/φ(N) from the number of its odd prime factors. Holding the number of factors fixed while increasing the primes makes the product of p/(p−1) approach one. The stated lower bound does not follow from those premises. [Claimed nonexistence argument, Section 3](https://www.preprints.org/manuscript/202506.2159)

With Lean 4.33.1 and the pinned Formal Conjectures environment, compile QuasiParity, QuasiCompletion, QuasiFinite and QuasiAudit in that order. The axiom audit reports only propext, Classical.choice and Quot.sound. QuasiParity supplies the classical odd-square proof. QuasiCompletion gives the one- and two-tail bounds, and QuasiFinite proves equivalence between existence and a nonempty finite candidate set for some m.

Beauty's Qwen3.6-35B-A3B supplied the bounded divisor-pair implementation on its first attempt. Its unmodified code matched independent grid enumeration for 1,682 coefficient tuples with 2,850 positive solutions. On 610 compatible core/base triples in the experiment it returned 289 positive integer pairs. None was a quasiperfect prime-power completion. Run `python3 check-tail-pairs.py` to reproduce.
