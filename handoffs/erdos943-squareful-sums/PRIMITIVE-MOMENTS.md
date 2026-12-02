# Lower bounds for moments of primitive powerful sums

Let C(n) count ordered pairs of positive, coprime powerful numbers adding to n. Let r(n) count all ordered powerful representations, including zero endpoints. For every fixed positive integer k, write z=2^(k−1). There is an explicit constant Aₖ>0 such that

```
liminf [Σ_{n≤X} C(n)^k] / [X (log X)^(z−1)] ≥ Aₖ.
```

This applies to r as well. In particular both empirical variances over n≤X grow at least on the order of log X, since their means are bounded. Both limsup values of log(count) log log n / log n along positive counts are at least log 2. These are lower bounds within the conjectured subpolynomial scale. [Exact gcd decomposition](PRIMITIVE.md) · [Bounded means](MEAN.md)

**A multiplicative subfamily.** Count the ordered representations n=x²+y² with x,y positive and coprime. For n>1 their number b(n) is zero if any prime 3 mod 4 divides n, or if 4 divides n. Otherwise it is 2 to the power of the number of distinct primes 1 mod 4 dividing n. In the Gaussian integers each such rational prime splits into two conjugate nonassociate Gaussian primes. Coprimality requires assigning its entire exponent to one conjugate. An inert prime cannot occur, and 1+i can occur at most once. This gives four unit choices before taking positive coordinates. The axes can occur in a primitive representation only at n=1. Each positive ordered pair is a different pair of powerful summands, with gcd one. Set b(1)=1 for the Euler product and omit this one term when bounding C. [Jacobi's two-square identity](https://dlmf.nist.gov/27.13)

**Moments of the subfamily.** The Dirichlet series of b(n)^k has local factors 1+2^(−s) at 2, 1 at each inert prime, and (1+(2z−1)u)/(1−u) at each split prime, with u=p^(−s). Factoring out ζ(s)^z L(s,χ₄)^z leaves

```
Hₖ(s) = (1+2^(−s))(1−2^(−s))^z
        · ∏_{p≡1 (4)} (1+(2z−1)u)(1−u)^(2z−1)
        · ∏_{p≡3 (4)} (1−u²)^z.
```

The linear terms cancel, so the remaining product converges absolutely and locally uniformly in Re(s)>1/2, and Hₖ(1)>0. Since z is a positive integer, the resulting Dirichlet series is analytic along Re(s)=1 except for its pole of order z at 1. Its leading Laurent coefficient is (π/4)^z Hₖ(1). The coefficients are nonnegative. Delange's Tauberian theorem therefore gives Σ b(n)^k ∼ Aₖ X (log X)^(z−1) with Aₖ=(π/4)^z Hₖ(1)/Γ(z). For k=1 this simplifies to 3/(2π), the primitive lattice-point density times the quarter-disk area. [Delange, 1954](https://www.numdam.org/articles/10.24033/asens.1023/)

**Pointwise lower bound.** Take n equal to the product of all primes p≤t in the class 1 mod 4. The prime number theorem for this progression gives log n∼t/2 and log b(n)∼(log 2)t/(2 log t). Substitution gives the stated limsup. [Prime number theorem for fixed progressions](https://www.math.tau.ac.il/~rudnick/courses/sieves2015/fixed%20progressions.pdf)

**Finite replay.** One algorithm multiplies conjugate Gaussian factors, the other combines modular square roots of −1 by the Chinese remainder theorem and applies the Euclidean algorithm. Their sorted lists agree for each product of the first k split primes, 1≤k≤15. Literal enumeration of both coordinates checks the small inputs. At k=15 this produces 32,768 different ordered coprime representations of 16,880,412,096,169,215,173,498,945. The general moment and limsup arguments above are conventional proofs. [Independent generators and comparison](gaussian-audit.py) · [Integer inputs and list hashes](gaussian-audit.json)

Lean independently verified all 32,768 coprime witnesses at the fifteen-prime input. The twelve-prime input has a second kernel certificate. Below 100,000,001, a multiplicative sieve and a direct enumeration of coprime lattice points agreed at every input. The sums of the first four powers of these square-only counts are 47,746,495, 285,458,141, 2,531,220,409 and 32,553,616,241. [32,768-witness receipt](GaussianAt15.log) · [Literal proof](GaussianAt15.lean) · [Independent moment replay](primitive-square-moments.cpp)
