# A periodic asymptotic for the moduli with one zero

Let E₁(X) count positive m≤X with exactly one zero in the fundamental Pell period. Set L=log log X and c=2/3. Then

    E₁(X) = (X/L) [F(log₂(cL))+o(1)],
    F(t) = (1/(2c)) Σ_{j∈ℤ} 2^(t−j) exp(−2^(t−j)).

The positive bounded function F is continuous, nonconstant and periodic with period one. In particular E₁(X) is of order X/log log X, and the set of m having two zeros has natural density one. The four-zero count has the smaller order X/(log X)^(17/24+o(1)). [Prime and integer classification](README.md)

## Which primes can obstruct a one-zero period?

For an odd prime p let e_p=v₂(r(p)), and T_k={p odd prime: e_p≥k}, k≥3. In F_{p²}, write α=1+√2, β=1−√2. Then e_p=v₂(ord(α/β)); the identity α/β=−α² follows from αβ=−1. When (2/p)=−1, α^(p+1)=−1, hence v₂(ord α)=v₂(p+1)+1. For p≡3 or 5 mod 8 this is respectively 3 or 2, yielding e_p=2 or 0. For split primes congruent to 7 mod 8 we have v₂(ord α)≤1 and e_p=1. Thus T_k is supported on p≡1 mod 8, where we put s=v₂(p−1).

In that cyclic group, e_p≥k precisely when v₂(ord α)≥k+1. For s=k+j with j≥1 this says α is **not** a 2ʲ-th power modulo p. Either square root of 2 gives the same answer because −1 is a 2ʲ-th power there and β=−α⁻¹. Let T_{k,j} be the corresponding class with this exact s. Its density among all primes is

    d_{k,j} = 2^(−k−j)(1−2^(−j)).

Here is a degree computation and its uniform version. For s=k+j let K_{j,s}=ℚ(ζ_{2ˢ},α^(1/2ʲ)). Its degree is 2^(s−1+j). The element α is not a square in ℚ(ζ_{2ˢ}); the real field ℚ(√α) has a nonreal conjugate over ℚ because 1−√2<0, so it cannot lie in an abelian extension. To see the conjugate, α is nonsquare already in ℚ(√2) by its negative norm. The binomial irreducibility criterion now gives [K_{j,s}:ℚ(ζ_{2ˢ})]=2ʲ (the cyclotomic field contains i, so the exceptional negative-four-times-a-fourth-power case is already a square). These are normal extensions because conjugation of √2 sends α to −1/α, and 2^(j+1)-th roots of unity are present. Equivalently these degrees follow from Moree, Lemma 3. Primes splitting completely in K_{j,s} are precisely p≡1 mod 2ˢ for which α is a 2ʲ-th power, up to ramification at 2. Subtract the analogous completely split count for K_{j,s+1} to impose exact s. Subtract this result from the primes with exact s to obtain the displayed d_{k,j}. Summing j≥1 gives δ_k=c·2⁻ᵏ, also given by Moree's tables. [Moree, §§3–5](https://doi.org/10.5802/jtnb.181)

## Uniform reciprocal-prime estimate

Fix B>0. Uniformly for integer k with |k−log₂ L|≤B and for each fixed η>0,

    Σ_{p≤X^η, p∈T_k} 1/p = cL/2ᵏ + o(1).

The same holds with X replaced in the upper limit by X/2ᵏ to any fixed positive power. Moreover, uniformly for 3≤k≤log₂ L+B and Y between X^(1/3) and X,

    Σ_{p≤Y, p∈T_k} 1/p ≥ bL/2ᵏ

for an absolute b>0 and sufficiently large X (depending on B).

To verify these assertions, fix a truncation J. For 1≤j≤J apply effective Chebotarev to the four complete-splitting conditions in the preceding difference. Their Galois fields have degree O_J(2ᵏ) and root discriminant O_J(2ᵏ): each is contained in the compositum of a fixed Galois field (containing all required 2ʲ-th roots, j≤J, and their conjugates) with a 2-power cyclotomic field of conductor O_J(2ᵏ). The root discriminant of a compositum is at most the product of the root discriminants, by the relative different or the discriminant inequality, and root discriminant increases in towers. The cyclotomic root discriminant is at most its conductor. Thus log|D_K|=O_J(2ᵏ(k+1)). For U=exp(L^10) and t≥U, the condition log t≥10[K:ℚ](log|D_K|)² of Lagarias–Odlyzko Theorem 1.3 holds uniformly. Their Theorem 1.4 (Stark's bound, normal case) gives 1−β₀ ≫_J 1/(2ᵏ(k+1)) for any possible exceptional real zero. The exponential error and exceptional-zero term in their Theorem 1.3 therefore give, uniformly in this range,

    π_{k,j}(t) = d_{k,j} Li(t) + O_{J,B}(t/(log t)³).

Indeed [K:ℚ]≪_{J,B}(log t)^(1/10) and (1−β₀)log t grows at least as a positive power of log t. Ordinary cyclotomic conditions satisfy the same estimates. Partial summation from U to Y gives d_{k,j}(log log Y−log log U)+o(1). Since log log U=10 log L, this equals d_{k,j}L+o(1) for the central k. For the lower bound alone use j=1, whose density is 2^(−k−2), and discard smaller primes; the uniform summation error O(1/(log U)²) is negligible compared with L/2ᵏ. [Lagarias–Odlyzko, *Effective Versions of the Chebotarev Density Theorem*, Theorems 1.3–1.4](https://aareyanmanzoor.github.io/assets/articles/lagarias-odlyzko.pdf#page=5)

For the upper bounds on discarded primes use the elementary consequence of Brun–Titchmarsh

    Σ_{p≤y, p≡1 mod 2ᵗ} 1/p ≪ (1+t+log log(3y))/2ᵗ  (t≥1).

Below 2^(2t) sum over all numbers 1+a2ᵗ, a≥1. Above this point partial summation of Brun–Titchmarsh gives the log log term. This bounds the primes below U by O_{B,J}(log L/L)=o(1) at central k, and the tail j>J up to X^η by O_B(2⁻ᴶ)+o(1). Send J to infinity after taking X to infinity. These arguments prove both estimates. [Montgomery–Vaughan, *The large sieve*, Mathematika 20 (1973)](https://doi.org/10.1112/S0025579300004708)

## The probability of avoiding T_k

Write Y=X/2ᵏ. For |k−log₂ L|≤B, among odd positive m≤Y the fraction having no prime factor in T_k equals

    exp(−cL/2ᵏ) + o_B(1).

Here is a direct finite inclusion–exclusion proof that allows the mean λ=cL/2ᵏ to vary in a compact interval. Fix an integer M≥2 and consider primes of T_k up to z=Y^(1/(2M)). The contribution from any fixed tuple of distinct odd prime factors is 1/d+O(1/Y), where d is their product and the sample is uniform on odd m. In every inclusion–exclusion term of order j≤M each product d≤√Y and has at most j! ordered realizations. Total rounding error for that term is O_M(Y^(−1/2)). The unordered reciprocal products equal λʲ/j!+o(1) by the reciprocal-prime estimate, because repeated prime factors cost O_{M,B}(Σ_{p∈T_k}p⁻²)=o(1) (each p>2ᵏ). The proportion divisible by a prime of T_k in (z,Y] is o(1) by subtracting the two reciprocal estimates and using the direct union bound, whose integer rounding cost is O(π(Y)/Y). Applying the even and odd Bonferroni truncations and then letting M grow gives the displayed probability. The exponential series converges uniformly for the compact range of λ.

For the small-k tail a uniform upper bound suffices. For the multiplicative indicator f of integers avoiding T_k we have

    Σ_{m≤Y} f(m) ≪ √Y + Y exp(−Σ_{p≤Y, p∈T_k}1/p).

Indeed log m=Σ_{pᵃ|m} log p and f(pᵃu)≤f(u). Summing over m and applying the elementary Chebyshev bound Σ_{pᵃ≤v}log p≪v gives Σ_{m≤Y}f(m)log m≪Y Σ_{u≤Y}f(u)/u. The latter harmonic sum is at most the Euler product over allowed primes, which is ≪log Y times the displayed exponential by Mertens. Divide by ½log Y above √Y. This proof gives absolute constants for every set T_k.

## Summation and periodicity

For k≥2 the one-zero condition on 2ᵏm is precisely avoidance of T_k, as proved in the [integer classification](README.md); define T₂ analogously. The slices k=0,1,2 together are o(X/L). For the first two use the prime-factor restrictions and Wirsing in the companion; for k=2, all e_p≤1 is a prime restriction of density 7/12, so its count is X/(log X)^(5/12+o(1)). For 3≤k<log₂ L−B the uniform bound above gives total

    ≪ Σ_k (X/2ᵏ)exp(−bL/2ᵏ) + O(√X log L)
    ≪ (X/L) Σ_{i≥0} 2^(B+i+1)exp(−b·2^(B+i−1)) + o(X/L).

For k>log₂ L+B the unrestricted size of all slices is O(X/(2ᴮ L)); this includes arbitrarily high powers of 2. In the central window, there are Y/2+O(1) odd m. Thus E₁(X) is given, to o(X/L) after sending B to infinity, by

    Σ_{k∈ℤ} X/(2·2ᵏ) exp(−cL/2ᵏ).

The added nonpositive k have exponentially small total. This expression equals (X/L)F(log₂(cL)). The defining series for F converges uniformly on compact sets by geometric decay at zero and exponential decay at infinity. Its Fourier coefficient at integer h equals

    Γ(1−2πih/log 2)/(2c log 2),

by unfolding the integral on [0,1] and changing variable x=2^(t−j). The gamma function has no zeros. In particular F has a nonzero first Fourier coefficient and average 1/(2c log 2). The oscillation is small but survives in the asymptotic. Every phase is attained along an unbounded sequence of X because log₂(c log log X) is continuous and unbounded; replacing X by its integer part changes this phase by o(1).

The starting point is the prime-rank distribution published by Moree and the established Pell rank/period structure. The effective uniform estimates, the rare-prime-factor argument, and the all-moduli periodic asymptotic here are a written extension. The official Lean file verifies the finite-field transfer and exact prime target under Moree's two rank-density premises.
