# A sieve upper bound for simultaneous prime digital statistics

Viktor Vincze (@vick33), with Codex, December 2026.

Let $v(0),\ldots,v(9)\in\mathbb Z^r$ be fixed vectors, $v(0)=0$, with real span of dimension $r\ge1$. For a nonnegative integer $n$ let $S(n)$ be the sum of the $v(a)$ over its decimal digits $a$. For each $\varepsilon>0$,
\[
 \#\{p\le X:\ p\text{ prime and every coordinate of } S(p)\text{ prime}\}
 \ll_{v,\varepsilon} \frac{\pi(X)}{(\log\log X)^{r-\varepsilon}}.
\]
Coordinates with negative or zero values are allowed in $v$, and a prime value means a positive rational prime. In particular this applies simultaneously to the first $r$ power sums of the digits for every $1\le r\le9$ by the Vandermonde determinant. It applies to the pair of ordinary and cubed digit sums as well. This gives a separate proof of zero density relative to all primes in the checked-in A091366 statement. The corrected Greathouse conjecture compares with the smaller set of primes having prime cubic digit sum. The stronger conclusions about that denominator follow from the independent local-limit argument. [Corrected conjecture and local-limit proof](https://github.com/vick33/open-math-agents/blob/9aa9d4f3bd9bfe7589655ce8d379bc71ee5f784f/handoffs/greathouse-digit-sums/joint-powers/README.md)

The argument uses a sieve upper bound for simultaneous primes in ordinary linear forms. Its digit estimates concern unrestricted integers.

## The distribution of two suffixes

Use the notation $e(z)=\exp(2\pi i z)$, and let $\|z\|$ be distance to the nearest integer. Fix $r$ indices $a_1,\ldots,a_r$ for which $v(a_j)$ are independent. If $b<100$, write $S(b)$ using its two digits, allowing a leading zero. For real $\xi$ and $\theta\in\mathbb R^r/\mathbb Z^r$ define
\[
  U(\xi,\theta)=100^{-1}\sum_{0\le b<100}e(\xi b+\theta\cdot S(b)).
\]
There is a constant $c>0$ depending only on the chosen vectors such that
\[
 |U(\xi,\theta)|\le \exp\left(-c\sum_{j=1}^r\|9\theta\cdot v(a_j)\|^2\right).
\]
Indeed $1-|U|^2$ is the average, over ordered pairs of digits in base 100, of $1-\cos$ of the phase differences times $2\pi$. This dominates a constant times the sum of the squared distances to integers of the phases at $b=a_j$ and $b=10a_j$, by comparison with the zero phase at $b=0$. Ten times the former phase minus the latter is $9\theta\cdot v(a_j)$. The triangle inequality and Cauchy–Schwarz give the assertion.

Take $K\ge2$ and $B=100^K$, and put $A=100^{\lfloor K/2\rfloor}$. For any positive integer $d$, denote by $N_d$ the number of ordered pairs $b,b'<B$, including equal pairs, with $b\equiv b'\pmod d$ and $S(b)=S(b')$. We claim
\[
 N_d\ll_v B^2 K^{-r/2}(1/d+1/A).
\]
For $F_D(\alpha,\theta)=\sum_{b<D}e(\alpha b+\theta\cdot S(b))$, orthogonality expresses $N_d$ as the integral over the torus of $d^{-1}\sum_{h<d}|F_B(h/d,\theta)|^2$. Split $b=A u+w$. The high-digit factor $F_{B/A}(A h/d,\theta)$ is bounded in absolute value by $(B/A)\exp(-c'K\sum_j\|9\theta\cdot v(a_j)\|^2)$ via the product over base-100 places. For the other factor,
\[
  \frac1d\sum_{h<d}|F_A(h/d,\theta)|^2
  \le \#\{w,w'<A:w\equiv w'\pmod d\}\le A(A/d+1).
\]
The integer matrix with rows $9v(a_j)$ has nonzero determinant. It maps the torus onto itself and preserves uniform probability measure. Integrating the Gaussian therefore costs $O_v(K^{-r/2})$, giving the claim. The same product estimate without a congruence, followed by Fourier inversion, gives
\[
 \max_z \#\{b<B:S(b)=z\}\ll_v B K^{-r/2}.
\]

## Uniform tuple sieve and its average

Work on $X<p\le2X$ and choose $B=100^{\lfloor(\log X)/(4\log100)\rfloor}$, $T=X/B$, so that $K\asymp\log X$. Fix an integer $m\ge2$ for the moment estimate. For a suffix $0\le b<B$ the candidate primes in its column have the form $Bt+b$, $t\le 3T$. Suffixes not coprime to 10 give no primes above $X$. For distinct suffixes $b_1,\dots,b_m$ coprime to 10 the number of $t$ giving primes above $X$ in all $m$ forms is at most
\[
 C_m\,\frac{T}{(\log X)^m}\prod_{i<j}g(|b_i-b_j|),
 \qquad
 g(h)=\prod_{\substack{p\mid h\\p>2m+5}}\left(1+\frac{C_m}{p}\right).
\]
This is the uniform upper-bound sieve for distinct linear forms. For an explicit uniform reference, apply Green and Tao, Theorem 1.1 at Fourier norm exponent 4, with $N=\lceil3T\rceil$. For $|\alpha|\le1/(10N)$ all terms of their exponential sum have real part bounded below by an absolute positive constant, hence the $L^4$ bound gives count $\ll_m\mathfrak S N/(\log N)^m$. All form coefficients are at most $N$. A vanishing local factor implies an obstruction at a prime $\le\max(5,m)$, and no tuple counted here is possible. For the remaining forms, a prime $p>2m+5$ away from every difference has local factor $(1-m/p)/(1-1/p)^m\le1$. If it divides a difference, the factor is at most $1+C_m/p$. The factors for the finitely many smaller primes are bounded in terms of $m$. The one-form version gives $O(T/\log X)$ primes in any fixed suffix column. [Green and Tao, *Restriction theory of the Selberg sieve, with applications*, Theorem 1.1 and (1.7)](https://arxiv.org/abs/math/0405581)

Let $n_z(t)$ count suffixes with $S(b)=z$ for which $X<Bt+b\le2X$ is prime. We have
\[
 \sum_{t,z} n_z(t)^m
 \ll_{m,v} \frac{T B^m}{(\log X)^m K^{r(m-1)/2}} .
\]
Tuples with a repeated suffix contribute $O_m(T B^{m-1})$, absorbed by the right side. On distinct suffixes the arithmetic-geometric mean inequality dominates the product of $s=\binom m2$ factors $g$ by the average of their $s$th powers. By symmetry choose a single designated pair. Write $g(h)^s=\sum_{d\mid h}a_d$. Its coefficients are nonnegative, vanish off squarefree $d$, and satisfy $a_d\le C'_m{}^{\omega(d)}/d$ on their support by expanding the Euler factors. Consequently
\[
 \sum_{d\ge1}a_d/d\ll_m1,\qquad
 \sum_{d\le B}a_d\ll_m(1+\log B)^{C'_m}.
\]
The first bound follows from an absolutely convergent Euler product and the second from Mertens' estimate for $\sum_{p\le B}1/p$. The sum of $g(|b-b'|)^s$ over distinct suffix pairs with equal digit vector is at most $\sum_{d\le B}a_d N_d\ll_{m,v} B^2K^{-r/2}$. After this pair is fixed, each of the other $m-2$ suffixes has at most $O_v(BK^{-r/2})$ choices by the single-vector bound. Applying the tuple sieve proves the moment estimate.

## From the moment estimate to prime values

The vector $S(b)$ for a uniform suffix is a sum of $2K$ independent bounded digit vectors. By Hoeffding, outside a box of coordinate radius $w\sqrt K$ about its mean lie at most $O_v(B\exp(-c_v w^2))$ suffixes. The one-form bound shows they account for $O_v(X\exp(-c_v w^2)/\log X)$ primes. Take $w=C_{m,v}\sqrt{\log\log K}$ large enough that this is $O_v((X/\log X)(\log K)^{-2r})$.

For each prefix $t$ the statistic of $Bt+b$ is $S(t)+S(b)$. In each coordinate of the central box, the required prime values lie in an interval of length $O_v(w\sqrt K)$. The elementary prime upper bound in any interval of length $H$ is $O(H/\log H)$ for $H\ge3$ (the one-dimensional Brun–Titchmarsh inequality). Thus at most
\[
 H_0\ll_v (w\sqrt K/\log K)^r
\]
central vectors $z$ are eligible, uniformly over prefixes. Hölder's inequality on all eligible pairs $(t,z)$ bounds their prime count by
\[
 (O(T)H_0)^{1-1/m}\left(\sum_{t,z} n_z(t)^m\right)^{1/m}
 \ll_{v,m}\frac X{\log X}\left(\frac{w}{\log K}\right)^{r(1-1/m)}.
\]
Choose $m$ with $r/m<\varepsilon/2$. For large $X$ the factor $w^{r(1-1/m)}$ costs at most $(\log K)^{\varepsilon/2}$. Summing dyadically, or first discarding primes below $\sqrt X$ and summing the remaining dyadic intervals, proves the assertion. This argument supplies an upper bound for every $X$.

## Any fixed number of digital power sums

The following extension holds in any fixed base $b\ge3$. For distinct positive integers $k_1,\ldots,k_R$, with no upper limit on the fixed integer $R$,
\[
 \#\left\{p\le X:\ p\text{ prime and }
  \sum_{\text{digits }a\text{ of }p}a^{k_j}
  \text{ prime for }1\le j\le R\right\}
 \ll_{b,k_1,\ldots,k_R,\varepsilon}\pi(X)(\log\log X)^{-R+\varepsilon}.
\]

Apply the moment calculation with the $b-1$ nonzero digit counts as the observable, mapping each digit to a distinct coordinate vector. In the block estimate use base $b^2$ and the indices $a$ and $ba$. Then $b$ times the first phase minus the second phase equals $(b-1)\theta\cdot v(a)$. The arithmetic primes dividing the base form a fixed finite set. Every preceding moment and suffix-tail estimate holds with dimension $s=b-1$ and $K\asymp\log X$.

In the central box of count vectors, freeze the counts of digits $2,\ldots,b-1$ and write $u$ for the suffix count of digit $1$. There are $O(H^{s-1})$ slices with $H\asymp w\sqrt K$. On a slice, the $R$ power sums are $u+h_1,\ldots,u+h_R$ for fixed nonnegative $h_i\ll_{b,k_1,\ldots,k_R}K$. The offsets are distinct: the central box guarantees a positive count of digit 2 once $X$ is large, and powers strictly increase at that digit. Each translated value on the central box exceeds a positive constant times $K$, since the counts of digits 1 and 2 are both of order $K$.

Here are details of a uniform interval sieve with enough accuracy. For an interval of at most $O(H)$ possible $u$, choose $z=H^{1/(\log\log H)^2}$ and set $\nu(p)$ equal to the number of prohibited classes $-h_i\bmod p$. Each prime $u+h_i$ in the central box exceeds $z$, so all their small divisors must be avoided. If $\nu(p)=p$ for any $p\le z$ the count is zero. Otherwise the sieve product satisfies
\[
  \prod_{p\le z}(1-\nu(p)/p)
  \ll_R (\log z)^{-R}(\log\log (3+K))^{C_R}.
\]
Indeed $\nu(p)=R$ outside the prime divisors of the nonzero integer $\Delta=\prod_{i<j}|h_i-h_j|\ll K^{O_R(1)}$, with $\Delta=1$ for $R=1$. At an exceptional prime $p>2R$ the correction factor is at most $1+C_R/p$. Split its Euler product at $\log(3+K)$. The small primes contribute $O((\log\log(3+K))^{C_R})$ by Mertens, while the sum of reciprocals of larger primes dividing $\Delta$ is bounded, using $\log\Delta\ll\log K$. The constants may depend on the fixed exponents and base.

For completeness, truncate the ordinary inclusion-exclusion upper bound at an even integer $l\asymp_R\log\log H$, choosing its constant sufficiently large. By the Chinese remainder theorem the error in replacing counts in the interval by interval length times local density is at most $\sum_{j\le l}(Rz)^j=H^{o(1)}$. The truncated main term exceeds the exact product by at most $\mu^{l+1}/(l+1)!$, where $\mu=\sum_{p\le z}\nu(p)/p\le R\log\log H+O_R(1)$, by the next Bonferroni bound in the independent residue model. Taking $l$ sufficiently large in terms of $R$ makes this error $O((\log H)^{-2R-1})$. As $\log z=\log H/(\log\log H)^2$, each slice allows at most
\[
 H(\log H)^{-R}(\log\log H)^{O_R(1)}
\]
values. The bound also holds when restricting the slice to a smaller interval by applying it to its original length-$O(H)$ box while imposing the same small-prime exclusions.

There are therefore at most $H^s(\log K)^{-R+o(1)}$ eligible central vectors per prefix. Applying the same $m$th moment of the $s$-dimensional digit counts and then Hölder gives the upper bound $(X/\log X)(\log K)^{-R(1-1/m)+o(1)}$ after taking $w$ sufficiently large to suppress the tails. Choosing fixed $m>2R/\varepsilon$ proves the assertion. This proof only uses prime-tuple upper bounds. It gives no lower bound for the occurrence of these prime patterns.


## Distinct signed linear scores

The slice argument also works for any fixed list of $R$ distinct nonzero integer linear forms on the vector of nonzero base-$b$ digit counts, including signed forms. The exponent in the same bound is $-R+\varepsilon$. Here $s=b-1$. We supply the changes to the proof.

First suppose the rows of coefficients $v_i$ are pairwise nonproportional over $\mathbb Q$. Choose an integer $A$ for which $d=(1,A,\ldots,A^{s-1})$ has $a_i=v_i\cdot d\ne0$ for every $i$. There are finitely many prohibited choices. Put $u=x_1$ and $z_j=x_j-d_j u$ for $j=2,\ldots,s$, where $x$ is the suffix count vector. This is a unimodular change of the integer lattice. There are $O(H^{s-1})$ transverse vectors $z$ in a central box of width $H\asymp w\sqrt K$. On every such line the allowed $u$ belong to an interval of length $O(H)$, and the scores of prefix plus suffix become $a_i u+h_i(z)$ with $h_i(z)=O(K)$.

For $i\ne j$, the affine determinant $a_i h_j(z)-a_j h_i(z)$ is nonconstant in the transverse coordinates. Indeed the vector $a_i v_j-a_j v_i$ is nonzero and perpendicular to $d$, so it has a nonzero component outside coordinate 1. Its zero set accounts for $O(H^{s-2})$ transverse lattice points. The union of degenerate slices therefore costs $O(H^{s-1})$ candidate vectors. If $s=1$, the nonproportional case has at most one row, so no pair needs checking.

On all other slices the sieve removes the roots of $a_i u+h_i(z)$ modulo primes up to the same $z_0=H^{1/(\log\log H)^2}$. First allow $O_R(z_0)$ points per slice to account for a score which is a positive prime at most $z_0$. Each nonconstant integer form takes each such value at most once. Outside the fixed primes dividing $\prod a_i$ and primes dividing the product of the nonzero determinants, the forms have exactly $R$ different roots. For all other primes the same upper bound for the sieve product holds, since the nonzero determinant product is at most $K^{O_R(1)}$. If any form vanishes identically modulo a sieving prime, it contributes no permissible points beyond the small values already set aside. The Bonferroni proof above now gives the same eligible-vector estimate. Both exceptional counts are absorbed in $H^s(\log K)^{-R+o(1)}$.

Finally, two distinct proportional rows either have negative ratio, making simultaneous positive values impossible, or have a fixed positive ratio different from 1. If two primes have that latter ratio, their values uniquely determine the numerator and denominator of the reduced ratio, as the primes are distinct. Hence one nonzero row is fixed to a constant and only $O(H^{s-1})$ central lattice vectors can qualify. This yields a power saving in $K$ under Hölder, sufficient for every fixed $R$. Identical rows impose a single requirement and may be removed before counting distinct scores.

The uniform tuple sieve and transfer from integer suffixes to primes concern only the prime inputs. The slice count applies to primes among the much smaller digital scores. These two uses operate at different scales.

