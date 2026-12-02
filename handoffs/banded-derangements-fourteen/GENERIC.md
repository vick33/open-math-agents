# Generic minimal recurrences for open and cyclic banded Toeplitz permanents

Viktor Vincze (@vick33), with Codex. 2 December 2026.

Let $p,q\ge1$ and $W=p+q$. Give the offsets $-p,-p+1,\ldots,q$ independent complex weights $t_0,\ldots,t_W$, with $t_0t_W\ne0$. Let $P(n)$ be the permanent of the open $n\times n$ Toeplitz section. Let $C(n)$ be the permanent with the same offsets taken modulo $n$, for $n>W$. On a nonempty Zariski-open set of weights, the least eventual homogeneous constant-coefficient recurrence orders are
\[
  \operatorname{ord}P=\binom Wq,\qquad \operatorname{ord}C=2^W .
\]
Both conclusions hold for **every primitive support**. Keep the two endpoints, retain any set of exponents whose greatest common divisor is one, assign independent weights to the retained exponents, and set all others to zero. The result also holds with any single missing interior weight, including the main diagonal. Independence of the remaining band parameters matters. For symmetric weights the open bound is smaller, and the zero-one symmetric derangement specialization is a separate problem.

Alekseyev and Khomovsky proved the binomial upper bound, established generic minimality for open determinants and explicitly left general generic minimality for permanents unasserted. Their cyclic determinant calculation gives all subset-product modes. Anwar gives the single-row transfer and the cyclic trace decomposition for permanents. We use these upper bounds and use characteristic two to obtain lower bounds over the characteristic-zero parameter spaces. [Alekseyev and Khomovsky, Sections 2.3, 4 and 7](https://arxiv.org/html/2609.13674v1) · [Anwar, Section 4](https://arxiv.org/html/2611.17812v1) · [Symmetric permanent bounds](https://arxiv.org/abs/2609.23224)

## Transfer dimension and eventual order

For the open problem the row transfer has one state per $p$-subset of a $W$-element window. The principal entry of its $n$-th power is $P(n)$. For the cyclic problem sum the traces of the same transfer on all occupancy sectors $h=0,\ldots,W$. A cyclic matching at $n>W$ lifts uniquely to a periodic matching on the integer line using its permitted offsets. Each occupied position in the window comes from an assignment within the preceding $W$ steps. Conversely a periodic walk forces every column to be filled before it exits and records each row's unique offset. The state at the fixed initial row is determined by the matching. Thus each matching is counted exactly once. The combined dimension is $\sum_h\binom Wh=2^W$. In the two sectors consisting of one state the transfers act by $t_0$ and $t_W$.

All sector transfers are invertible when $t_0t_W\ne0$. This follows by solving simultaneously the even-mask and odd-mask row equations. Hence the sequences extend backward, and a putative eventual recurrence holds throughout the transfer range. Its residual sequence obeys the transfer characteristic polynomial, which has nonzero constant coefficient, so a zero tail forces all earlier residual terms to be zero. It suffices to find a single nonzero $d$-by-$d$ Hankel minor, where $d$ is the relevant dimension. Its entries, using $n>W$ for the cyclic one, are integer polynomials in the weights. [Inverse of the transfer](RECIPROCITY.md)

## A characteristic-two certificate

Here permanent and determinant agree term by term. Start with independent variables $z_1,\ldots,z_W$ over $\mathbf F_2$ and set $t_j=e_{W-j}(z_1,\ldots,z_W)$, where $e_j$ is the elementary symmetric polynomial and $e_0=1$. The monic band symbol is $\prod_i(s+z_i)$. A nonzero value of a Hankel minor under this substitution proves that the original integer polynomial remains nonzero after reduction modulo two. It is consequently nonzero over the complex numbers.

Write $z_I=\prod_{i\in I}z_i$ and $\Delta(I)=\prod_{i<j,\ i,j\in I}(z_i-z_j)$. Dual Jacobi–Trudi identifies the open determinant, after transposition, with the rectangular Schur polynomial for $(n^q)$. Its bialternant has first $q$ exponent columns $n+W-1,\ldots,n+W-q$ and the remaining columns $W-q-1,\ldots,0$. Expanding on those first columns gives
\[
 P(n)=\sum_{|I|=q} c_I z_I^n,\qquad
 c_I=\frac{z_I^{W-q}\Delta(I)\Delta(I^c)}{\Delta([W])}.
\]
All signs coincide in characteristic two. Both determinant identities are integral symmetric-polynomial identities before reduction. All coefficients are nonzero and the distinct squarefree monomials $z_I$ give distinct nonzero modes.

For the cyclic determinant write $S$ for the cyclic permutation matrix. The band matrix is $S^{-p}\prod_i(S+z_i I)$. In characteristic two $\det S^{-p}=1$ and $\det(S+z_i I)=1+z_i^n$. This remains true when the field characteristic divides $n$. Therefore
\[
 C(n)=\prod_{i=1}^{W}(1+z_i^n)=\sum_{I\subseteq[W]}z_I^n .
\]
All $2^W$ subset products occur.

For either expansion $u(n)=\sum_{i=1}^{d} c_i\lambda_i^n$, the Hankel matrix $(u(N+i+j))_{0\le i,j<d}$ factors as $V\operatorname{diag}(c_i\lambda_i^N)V^\mathsf{T}$ with $V_{ji}=\lambda_i^j$. The factors are invertible. Take $N=0$ for the open sequence and $N=W+1$ for the cyclic sequence. Both polynomial minors are simultaneously nonzero, so their product defines the required nonempty open set after lifting to characteristic zero.

## Arbitrary primitive supports

Let $S\subseteq\{0,\ldots,W\}$ contain both endpoints and satisfy $\gcd(S)=1$. Set every weight outside $S$ to zero and keep the allowed coefficients independent. Both generic orders above still hold. We prove that the roots of the generic symbol are multiplicatively independent in characteristic two.

Put $k=\overline{\mathbf F_2}$, $K=k(t_s:s\in S)$, and $f(Y)=\sum_{s\in S}t_sY^s$. The symbol is irreducible in $K[Y]$. Indeed it is monic linear in $t_0$ over the polynomial ring in $Y$ and the remaining coefficients, and its content as a polynomial in $Y$ is one. At least one exponent is odd, so $f$ is separable. Write $G$ for its Galois group. Fix a root $x$. Eliminating $t_0$ identifies $K(x)$ with $k(x,t_s:s>0)$, where the displayed generators are algebraically independent. Otherwise $x$ would be algebraic over the field of the other coefficients and $t_0=-\sum_{s>0}t_sx^s$ would be algebraic over that field too.

Over $k(x)[Y]$ the polynomials $(Y^s-x^s)/(Y-x)$, for $s\in S\setminus\{0\}$, have gcd one. This follows by the Euclidean algorithm for the exponents in $\gcd(Z^a-1,Z^b-1)$, with $Z=Y/x$. The sum of those polynomials times the independent $t_s$ is therefore a primitive linear form, irreducible in $k(x)[Y,t_s:s>0]$. Its degree in $Y$ is $W-1>0$, so it is still irreducible after adjoining the coefficient fractions. It equals $f(Y)/(Y-x)$ in $K(x)[Y]$. The stabilizer of $x$ acts transitively on the other roots, and $G$ acts doubly transitively on all $W$ roots.

Extend the $t_0$-adic valuation to the splitting field and normalize it by $v(t_0)=1$. The other coefficients are units. All roots are integral because the leading coefficient is a unit. Reducing the split polynomial shows that exactly $d=\min(S\setminus\{0\})$ roots have positive valuation, counted with multiplicity. Indeed, the reduced polynomial has a zero of exact order $d$. For a positive-valuation root $z$, among the nonconstant terms $t_dz^d$ has strictly lowest valuation. Cancellation with the constant coefficient requires $v(z)=1/d$. The remaining roots have valuation zero. Because $W\ge2$ and $\gcd(S)=1$, we have $0<d<W$.

Suppose $\prod_i z_i^{a_i}=1$ with $a_i\in\mathbb Z$. Applying each Galois conjugate of the valuation gives $\sum_{i\in B}a_i=0$ on every translate $B$ of the set of positive-valuation roots. Form the zero-one incidence matrix $M$ of these translates, allowing a row for each group element. Double transitivity gives a constant column count $r$ and a constant overlap $\lambda$ for any two different columns. A fixed column gives $\lambda(W-1)=r(d-1)$, hence $r>\lambda\ge0$. Over the real numbers,
\[
  0=\|Ma\|^2=(r-\lambda)\sum_i a_i^2+\lambda\left(\sum_i a_i\right)^2 .
\]
Thus $a=0$. In particular all squarefree subset products are distinct, including products of different sizes. Dividing $f$ by $t_W$ normalizes the symbol; this divides each permanent of size $n$ by $t_W^n$ and preserves the exact order. The rectangular and cyclic expansions and the nonsingular Hankel minors from the preceding section now apply to the roots of this sparse symbol. Lifting the two nonzero minors proves both claims in characteristic zero.

Deleting one interior weight for $W\ge3$ leaves primitive support. If exponent 1 is deleted, exponents 2 and 3 remain.

The case $W=2$ has $p=q=1$. For a missing diagonal, $P(2m)=(t_0t_2)^m$ and $P(2m+1)=0$, which gives order two. On the cycle of length $n\ge3$ the two directed cycles contribute $t_0^n+t_2^n$. Every other matching consists of adjacent transpositions and occurs only when $n$ is even, when two such tilings contribute $2(t_0t_2)^{n/2}$. Over the complex numbers the four generic modes are $t_0,t_2,\sqrt{t_0t_2},-\sqrt{t_0t_2}$ with nonzero coefficients. This gives order four.

The field reduction proves a statement about generic weights. Establishing an exact order at a particular symmetric specialization requires a separate argument, as in the [width-fourteen certificate](WIDTH14.md).
