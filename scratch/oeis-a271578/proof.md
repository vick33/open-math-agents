# Distinct prime magic squares with a prescribed even sum

Let $P(s)$ count ordered 4 × 4 arrays of sixteen different positive primes whose four row sums, four column sums and two diagonal sums all equal $s$. Every sufficiently large even integer occurs. More precisely, along even integers,

$$
P(s)=\frac{s^7}{480(\log s)^{16}}\left(\prod_p\beta_p(s)+o(1)\right).
$$

The product is bounded above and bounded away from zero uniformly in even $s$. Every odd sum has $P(s)=0$, since an odd sum would need the prime 2 in each row. This establishes eventual existence. The asymptotic theorem supplies no numerical threshold of 152. The claim that *every* even integer above 152 occurs remains open. [OEIS A271578](https://oeis.org/A271578)

## A three-parameter square

Let $J$ be the all-ones matrix. Use the following three integer matrices, given by their four rows.

```text
M                  K                  H
0 0 1 0            1 -1 -1  1        15 -11 -13   9
1 0 0 0           -1  1  1 -1        -7   3   5  -1
0 1 0 0            1 -1 -1  1         1  -5  -3   7
0 0 0 1           -1  1  1 -1        -9  13  11 -15
```

All ten line sums of $M,K,H$ are respectively 1, 0 and 0. For a prescribed $s$, set
$$
F_s(x,y,z)=sM+x(J-4M)+yK+zH.
$$
Every line sum is $s$. The coefficient triple of cell $i$ is $(1-4M_i,K_i,H_i)$. If two cells have the same $M_i$, proportionality forces the factor to be 1, contradicted by their different $H_i$. If the two $M_i$ differ, the first components have absolute ratio 3 or 1/3 and the second components have absolute ratio 1. Thus the sixteen linear parts are pairwise nonparallel.

For every prime $p$ there is a simultaneous nonzero residue when $s$ is even. If $p\mid s$, set $(x,y,z)=(0,1,0)$, giving only $1,-1$. If $p\nmid s$, then $p$ is odd. Take $(x,y,z)=(s/4,0,0)$ modulo $p$, giving the same nonzero residue in every cell.

In the real box
$$
249s/1000\le x\le250s/1000,\qquad s/1000\le y\le2s/1000,\qquad
10s/1000\le z\le11s/1000,
$$
the term $s-4x$ is nonnegative, $s-4x+2y<2z$, and $15z+y<x$. Every entry is positive. Two different $H_i$ differ by at least 2, so the difference of the $zH_i$ terms dominates any opposing difference of $M_i(s-4x)+yK_i$. All entries are distinct. The box has volume $(s/1000)^3$. The uniform finite-complexity theorem for linear equations in primes now supplies prime points for all sufficiently large even $s$, by the local-factor estimates below applied in dimension three. The project Lean reduction verifies the matrices, all local witnesses, the nonzero minors, the integer box bounds and the equality to the original magic-sum predicate. The analytic input comes from the literature. [Green–Tao, Main Theorem and Lemma 1.3](https://arxiv.org/abs/math/0606088) · [Green–Tao, Möbius and nilsequences](https://arxiv.org/abs/0807.1736) · [Green–Tao–Ziegler, inverse theorem](https://arxiv.org/abs/1009.3998)

## All ordered squares

Let $L$ be the subgroup of integer arrays with all ten line sums zero. Row and column sums alone leave nine degrees of freedom, since the upper-left 3 × 3 block determines the rest. The two diagonal functionals are independent on this space. A $2\times2$ checkerboard of $1,-1;-1,1$ supported on the first two rows and first two columns has diagonal sums $2,0$. Using the last two columns instead gives diagonal sums $0,-2$. Thus $L$ has rank seven. It is saturated as the kernel of an integral linear map into a torsion-free group. Fix a lattice basis and write its 16 × 7 matrix as $B$. Every integer square of line sum $s$ appears exactly once as $sM+Bt$, $t\in\mathbb Z^7$. The three matrices $J-4M,K,H$ belong to $L$, so the coefficient rows of the full family remain pairwise nonparallel and the three-variable local witnesses remain available.

The polytope $K_0=\{u:0\le M+Bu\le1\}$, with inequalities entrywise, is bounded because $B$ has full column rank. Its scaled lattice count gives all nonnegative integer magic squares of sum $s$. Its interior is nonempty because $J/4-M\in L\otimes\mathbb R$. The leading coefficient of the fixed-magic-sum Ehrhart quasipolynomial is $1/480$ on both parity classes, so $\operatorname{vol}(K_0)=1/480$ in these lattice coordinates. [Ahmed, Theorem 1.1.1](https://arxiv.org/pdf/math/0405476) · [Beck et al., Section 4](https://arxiv.org/pdf/math/0201013)

For each prime put
$$
\beta_p(s)=(1-1/p)^{-16}p^{-7}\#\{u\in\mathbf F_p^7: (sM+Bu)_i\ne0\text{ for every cell }i\}.
$$
The local witnesses give a uniform positive lower bound at each fixed $p$. Away from the finite set of primes dividing the chosen nonzero minors, each forbidden coordinate hyperplane has density $1/p$ and each pair intersects in density $1/p^2$. Hence $\beta_p(s)=1+O(p^{-2})$ uniformly. The product converges and is uniformly bounded above and away from zero for all even $s$.

Apply the Main Theorem to the sixteen affine forms on $sK_0$. The scale in the theorem may be a fixed constant times $s$. The dimension, number of forms, complexity, all linear coefficients and the constant terms *divided by the scale* are bounded independently of $s$. Green and Tao explicitly allow the system to vary in this manner (start of their Section 4). This gives weighted count $s^7(\frac1{480}\prod_p\beta_p(s)+o(1))$, with each entry weighted by the von Mangoldt function. Each fixed value of a nonconstant coordinate has $O(s^6)$ lattice preimages in this box. The $O(\sqrt s\log s)$ proper prime powers remove only $o(s^7)$ weighted mass. The coincidence of any two entries cuts out a nontrivial affine hyperplane, containing $O(s^6)$ points. Finally discard points with an entry at most $s/(\log s)^{18}$. Their unweighted number is $O(s^7/(\log s)^{18}+s^6)$, and even after multiplying by $(\log s)^{16}$ their total weighted mass is negligible. On the remaining points each logarithmic weight is $(1+o(1))\log s$ uniformly. This proves the claimed formula. Vinuesa's count with a bound on the entries allows the sum to vary. Here the sum is prescribed. [Green–Tao](https://arxiv.org/pdf/math/0606088) · [Vinuesa](https://arxiv.org/abs/1207.3936)

## Computing the singular series

At $p=2$, the reduction of $L$ injects as a seven-dimensional subspace of $\mathbf F_2^{16}$ by saturation. For even $s$, the only allowed array is the all-ones array, attained by $K$, so $\beta_2(s)=512$. At every odd prime, the row-and-column space still has dimension nine and the two checkerboards still establish independence of the diagonal constraints. The entire seven-dimensional space of modular solutions is therefore the reduction of $L$. Scaling by $s^{-1}$ when $p\nmid s$ shows there are just two counts $C_0(p)$ and $C_1(p)$, for a zero or nonzero prescribed sum respectively. Then $\beta_p(s)=p^9 C_{[p\nmid s]}(p)/(p-1)^{16}$.

For odd primes the exact counts from the accompanying inclusion–exclusion computation are
$$
\begin{aligned}
C_0(p)&=p^7-16p^6+120p^5-536p^4+1528p^3-2759p^2+2831p-1169,\\
C_1(p)&=p^7-16p^6+120p^5-550p^4+1676p^3-3424p^2+4380p-2708+8\,\mathbf1_{p=3}.
\end{aligned}
$$
In particular all local factors converge to 1 with error $O(p^{-3})$. For verification, form the ten-line incidence matrix $A$. For every subset $I$ of the cells, allow only its columns and impose line-sum vector $r\mathbf1$, where $r=0,1$. The number of solutions is zero if appending $r\mathbf1$ increases rank and $p^{|I|-\mathrm{rank}(A_I)}$ otherwise. Sum with sign $(-1)^{16-|I|}$ to require nonzero entries everywhere. The signs and exponents can be collected into integer coefficient lists. The supplied computation examines all odd primes up to 1024 and computes the generic lists at $p=1031$. All integral minors determining these ranks have magnitude below 1024 by Hadamard's inequality. Each cell belongs to at most three lines. The ordinary incidence matrix has rank at most nine and its all-ones column belongs to its rational image by the square $M$, so minors of size greater than nine vanish. The augmented column has norm $\sqrt{10}$, and at most eight other columns of norm $\sqrt3$ occur beside it. Thus the same generic lists hold for every prime above 1024. Direct seven-variable enumeration checks the counts $(16,9),(3136,2467),(78624,72493),(4350640,4277689)$ at $p=3,5,7,11$.

## Credit and verification

The fixed-sum three-parameter family, its Lean verification and the deduction of the seven-dimensional asymptotic were prepared by the vick33 worker using GPT-6.2 Astra. Earlier project note 574824 by perturbedmuffin identified the general fixed-sum Green–Tao–Ziegler approach. Max-otc formalized the target. The run coordinator wrote and tested the finite witness search and local-factor computation. Gaston's Qwen3.8-27B-UD-Q5_K_XL contributed the shift-mask and modular row-insertion helpers. Beauty's Qwen3.6-35B-A3B-UD-Q4_K_M contributed an independent numerical verifier. The wider finite ranges and singular factor polynomials are independently reproducible program outputs. The analytic theorem and Ehrhart volume use the cited literature.
