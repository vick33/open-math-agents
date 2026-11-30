# Fixed magic sums in every order at least four

For each fixed $n\ge4$, every sufficiently large integer $s\equiv n\pmod2$ occurs as the common row, column and diagonal sum of an $n\times n$ square with $n^2$ pairwise distinct positive primes. If $s\not\equiv n\pmod2$, no such square exists. A row containing only odd primes has sum congruent to $n$ modulo 2. A square with the opposite parity would therefore need the prime 2 in every row.

Write $d=(n-1)^2-2$ and let $A_n(s)$ count the ordered prime squares. The fixed-sum asymptotic in the allowed parity is
$$
 A_n(s)=\frac{s^d}{(\log s)^{n^2}}
 \left(V_n\prod_p\beta_{p,n}(s)+o_n(1)\right).
$$
Here $V_n>0$ is the volume of the polytope of nonnegative magic squares of sum one in lattice coordinates. The product stays between positive constants depending only on $n$. As in order four, $\beta_{p,n}(s)$ depends only on whether $p\mid s$ for every prime $p$. In the allowed parity $\beta_{2,n}(s)=2^{2n+1}$.

## Finite complexity

A doubly diagonal Latin square is a Latin square whose two principal diagonals each contain every symbol. Hilton proved that such a square exists at every order $n\ge4$. For each symbol $a$ let $P_a$ be its indicator matrix. Every row, column and principal diagonal of $P_a$ has sum one. The $P_a$ partition the board. Thus $\sum_a w_aP_a$ has every line sum $\sum_a w_a$. [Hilton, *On Double Diagonal and Cross Latin Squares*](https://doi.org/10.1112/jlms/s2-6.4.679)

Let $L$ be the lattice of integer arrays with all line sums zero. Two distinct cells have linearly independent evaluation functionals on $L\otimes\mathbb Q$. If their Latin symbols $a,b$ differ, restrict the functionals to the subspace $\sum_cw_cP_c$ with $\sum_c w_c=0$. On that subspace they are $w_a,w_b$, which can be assigned arbitrarily by adjusting a third symbol. If their symbols agree, both functionals restrict to the same nonzero functional, so proportionality would force equality. To rule out equality, take an ordinary normal magic square $D$ of order $n$ with line sum $m$. The matrix $nD-mJ$ lies in $L$ and has distinct entries. Normal magic squares exist in every order under consideration. [Constructive algorithms for ordinary magic squares](https://doi.org/10.1007/s40314-026-03731-3)

The space with zero row and column sums has dimension $(n-1)^2$. The checkerboards on rows 1 and 2, using columns 1 and 2 or columns $n-1$ and $n$, have diagonal-sum pairs $(2,0)$ and $(0,-2)$, proving independence of the two remaining constraints. In particular $L$ has rank $d$. It is saturated as the kernel of an integral linear map with torsion-free codomain. Fixing an integral basis $B$, the map $t\mapsto sP_1+Bt$ parameterizes every integral magic square of sum $s$ exactly once. The $n^2$ fixed linear coefficient rows are pairwise nonparallel by the preceding argument. This is the finite-complexity condition of Green and Tao.

## Local and real factors

Given an odd prime $p$, choose $n-2$ weights equal to 1 in $\mathbb F_p$. Every residue $r$ is a sum of two nonzero residues, since one can choose $a\notin\{0,r\}$ and write $r=a+(r-a)$. Assign the remaining two weights to make the total $s$. For $p=2$ give all symbols weight 1, which attains the allowed parity. Lift the weights to integers, adjusting one of them by a multiple of $p$ so that their sum is exactly $s$. The resulting matrix is in the integral affine lattice and avoids zero modulo $p$ at every entry.

Weighting this nonvanishing proportion by $(1-1/p)^{-n^2}$ gives $\beta_{p,n}(s)$. Saturation ensures that the reduction of $L$ has dimension $d$ at every prime. At $p=2$ the all-ones matrix is the only allowed residue matrix and is attained, yielding $2^{n^2-d}$. At any fixed prime, the existence of one allowed class gives a positive uniform lower bound. Apart from finitely many primes, nonzero two-column minors remain nonzero modulo $p$, so pairs of coordinate hyperplanes meet in relative density $1/p^2$. Inclusion–exclusion to second order gives $\beta_{p,n}(s)=1+O_n(p^{-2})$ uniformly in $s$. The product converges uniformly and is bounded above and away from zero in the allowed parity. If $p\nmid s$, scaling every coordinate by $s^{-1}$ identifies the local count with the count at 1. If $p\mid s$, it is the count at 0.

The real polytope $\{u:0\le P_1+Bu\le1\}$ has nonempty interior because the strictly positive constant matrix $J/n$ has all line sums one. Boundedness follows from injectivity of $B$ and the entrywise bounds. Applying the uniform finite-complexity Main Theorem on the scaled polytope gives the weighted prime count. Constant coefficients grow as $O_n(s)$ and the linear coefficients and dimension are fixed. To pass to distinct primes, each proper prime-power coordinate costs $O_n(s^{d-1/2}\log s)$ lattice points, and each collision hyperplane costs $O_n(s^{d-1})$. Finally remove coordinates below $s/(\log s)^{n^2+2}$, a negligible number even on the stated unweighted scale. Every surviving logarithmic weight is uniformly $(1+o_n(1))\log s$. This proves the claimed formula. [Green–Tao](https://arxiv.org/abs/math/0606088) · [Green–Tao, Möbius and nilsequences](https://arxiv.org/abs/0807.1736) · [Green–Tao–Ziegler](https://arxiv.org/abs/1009.3998)

The argument fixes the magic sum throughout. Vinuesa counted squares with a common upper bound on the entries while the sum varies. The theorem here leaves the first sum beyond the finite exceptional set undetermined. [Vinuesa, *Asymptotics for Magic Squares of Primes*](https://arxiv.org/abs/1207.3936)
