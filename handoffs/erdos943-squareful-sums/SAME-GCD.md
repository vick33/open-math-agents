# A frequency bound for small classes with a common gcd

Write L=log X, α=1−2^(−1/3), κ=2^(2/3)−1 and δ=α−β for a fixed 0≤β<α. Choose an ordered positive powerful pair uniformly among those with sum at most X. The probability that its sum and gcd together identify a class of at most L^β ordered pairs is

```
O( L^(−3δ/5) (log L)^((3κ+2)/5) ).
```

Let V(Y) count integers through Y representable as a sum of two powerful numbers. We use V(Y)≪Y(log Y)^(−α)(log log Y)^κ. Write H=L^(−δ)(log L)^κ. The uniform gcd tail from the preceding proof bounds the probability of gcd g>√X by O(X^(−1/4)). [Blomer–Granville, Corollary 2](https://dms.umontreal.ca/~andrew/PDF/quadraticforms.pdf) · [Uniform gcd tail](GCD-TAIL.md)

For g≤√X, normalize the pair to coprime (m,n). Let R be the product of the primes of exponent one in m or n. Then g is powerful and R divides g, hence R² divides g. Both R²m and R²n are powerful. For fixed g,R each distinct sum m+n therefore produces a distinct representable sum at most XR²/g. This last cutoff lies between √X and X. Each exceptional sum-and-gcd class contributes at most L^β pairs, so for fixed g,R their number is O((X/g) H R²).

Alternatively partition the prime factors of R between m and n, which is possible because m,n are coprime. If r is the product assigned to m, then m/r is powerful, and n/(R/r) is powerful. The number of pairs for this assignment is O(X/(g√R)) by the powerful counting estimate in each coordinate. There are 2^ω(R) assignments.

Finally sum the smaller of these bounds over g,R. For squarefree R, the sum of 1/g over positive powerful multiples of R is O(u(R)/R²), where u(R)=∏_{p|R}(1−1/p)^(−1). This follows by requiring a positive exponent in each of the indicated factors of the absolutely convergent powerful Euler product at 1. Extend u to all integers by the same prime-support formula. Its divisor expansion uses nonnegative squarefree coefficients h(d) with h(p)=1/(p−1). Hence Σ_{R≤U}u(R)≪U. Also Σ_{R≤U}u(R)2^ω(R)≪U(1+log U), since 2^ω≤τ, τ(dj)≤τ(d)τ(j), and Σ_d h(d)τ(d)/d converges.

The contribution from R≤U is O(XHU). The remaining contribution is O(X U^(−3/2)(1+log U)) by dyadic summation. Take U=H^(−2/5)(log(1/H))^(2/5). Division by the total pair count, asymptotic to a positive constant times X, gives the result. The finite low-class inequality underlying the earlier bound is kernel-checked. [Finite fiber lemma](Erdos943FiniteFibres.lean) · [Exact critical and supercritical gcd moments](CRITICAL-MOMENTS.md)
