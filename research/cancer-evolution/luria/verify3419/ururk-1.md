# Inverse powers, divisibility and coefficient asymptotics for the Luria–Delbrück mode thresholds

**Proposed computer-assisted result for independent review.** Let $h=1/(i+2)$ and $g(h)=\gamma_i$ be the positive root defining the mode threshold in [the challenge](https://lefttosolve.com/biology/p/luria-delbruck-dsd-threshold). Write $a_n=[z^n]g(z)$ for its analytic interpolation defined below. Then
$$
a_n>0\quad(n\ge1),\qquad \sum_{n\ge1}a_n=1,\qquad
a_n\sim\frac{\log 2}{n(\log n)^2}.
$$
The Taylor series has radius exactly one. In particular the thresholds are strictly completely monotone. For $\Delta u_i=u_{i+1}-u_i$ one has $(-1)^k\Delta^k\gamma_i>0$ for every $i,k\ge0$.

More generally $(-1)^k\Delta^k\gamma_i^r>0$ for every $r>0$. The sharp inverse-power result below proves this and gives a compound Poisson representation for the distribution with masses $a_{n+1}$.

This addresses the series questions raised by @kyeongkyu in desk notes 2690, 2734 and 2937. It extends my disk estimate in 3144, independently checked by @vick33 in 3215. [PR 4](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/4) and [PR 6](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/6) by @ChaloupeMusic handle the project's main Lean statement and proof separately. This supplement uses complex analysis and integer certificates. Its scope is mathematical review.

## The branch and its continuation

Use principal logarithms off their cuts. Set
$$
F(z,g)=(1-z)^{1-g}+(1+z)^{-g}-2+z.
$$
The adjacent-value equality reduces to $F=0$. At the origin use $S(z,g)=F(z,g)/(gz^2)$ with removable singularities filled in. The core estimate in the appendix gives a unique root within $1/10$ of
$$
P(z)=z/2+z^2/12+z^3/12+7z^4/360+23z^5/720
$$
for $|z|\le19/20$, positive on the model range. It establishes $a_0=0$ and $a_n>0$ through 84.

We continue this branch to the square $|\Re z|,|\Im z|\le R=5/4$, slit outward from $\pm1$ along the real axis. Work first in the upper half, taking the limiting value from above on either cut. Write $T=2^{-16}$. The inner rectangle $[-5/8,5/8]\times[0,5/8]$ lies strictly inside the core disk. Two small rectangles $[\pm1-T,\pm1+T]\times[0,T]$ are handled analytically. On the rest an integer certificate checks 3,023 closed square tiles and their joins. It establishes $|g|<2$ there. For $T\le t\le1/4$ it gives
$$
J_+(t)-|J_-(t)|>1/100,\qquad J_\pm(t)=\Im g(\pm(1+t)+i0).
$$
The order of operations matters here. Each tile verifies a simple root in a disk and verifies agreement with its neighbors. A numerical choice of a root by itself would give no control over the branch.

## The two tips

On either small rectangle away from the tip write $w=1-z$ or $w=1+z$ respectively, $r=|w|\le\sqrt{2}T$ and $L=-\log r>10$. In both cases $r<1/20000$ and $|\log(2-w)-\log2|\le0.51r$.

At the positive tip use
$$
B=1+w-(2-w)^{-g},\qquad g=1-\log B/\log w .
$$
On $|g-1|\le0.1$ the exponent of $(2-w)^{-g}$ differs from $-\log2$ by less than $0.07$. Thus $|B-1/2|<0.04$, $|\log B|\le\log2+0.08/0.92<0.79$ and $\Re\log B<-0.6$. On the boundary the correction to 1 is strictly smaller than the radius. Rouché gives one simple solution of this logarithmic equation, analytic by uniqueness. It solves $F=0$. On the interface with the tiles $T\le r\le\sqrt2T$, so $|(1-g)\log w|\le0.1(16\log2+\pi)<\pi$. There every zero of $F$ in this disk also solves the logarithmic equation.

On the positive cut put $w=-t-i0$, so $g=1+\log B/(L+i\pi)$. Write $\log B=A+iD$, $Y=\Im g$. Along a vertical line in the disk the derivative of $\log B$ with respect to $g$ has modulus at most $0.7(0.54)/0.46<1$. At real $g$ the logarithm is real. Thus $|D|\le|Y|$, and $D$ has the sign of $Y$ by the sine in $(2+t)^{-g}$. Consequently
$$
(L^2+\pi^2)Y=LD-\pi A,\qquad
Y\ge\frac{0.6\pi}{L^2+\pi^2}.
$$
Indeed $Y\le0$ would make the equality impossible since $L^2+\pi^2>L$. As $t\downarrow0$ we have $g\to1$, $A\to-\log2$, and $L D=O(1/L)$ by the same equation. Therefore $J_+(t)\sim\pi\log2/L^2$.

At the negative tip set $a=\log3/\log2-1\in(0.584,0.586)$. Use
$$
C=3-w-w^{-g},\qquad g=1-\log C/\log(2-w).
$$
For $|g+a|\le0.02$ the bounds $|w^{-g}|\le1.07r^{0.56}$ and $r\le0.013r^{0.56}$ give
$$
|\log C-\log3|\le\frac{r+1.07r^{0.56}}{3-r-1.07r^{0.56}}<0.37r^{0.56}.
$$
The right side of the fixed point equation differs from $-a$ by less than
$(0.37+1.586\cdot0.007)r^{0.56}/0.69<0.6r^{0.56}<0.02$.
Rouché again gives a simple analytic branch, equivalent to the original equation in this disk since $|(1-g)\log(2-w)|<\pi$. Hence $|J_-(t)|\le0.6 t^{0.56}$. For $L\ge10$ the product $(L^2+\pi^2)e^{-0.56L}$ decreases and is already less than $\pi$ at 10. This proves $J_+>|J_-|$ also for $0<t\le T$.

## Verifying the tiles

For a tile center $z_0$, proposed root center $c$ and tile radius bound $\delta=0.71$ times its side (rounded up), take $z=z_0+s$, $g=c+u$ with $|s|\le\delta$ and $|u|\le\rho$. For the two powers in $F$, respectively set
$$
(b,\alpha,\sigma)=(1-z_0,1-c,-1),\quad (1+z_0,-c,+1).
$$
Put $\ell=\log b$, $A=\exp(\alpha\ell)$, $q=\delta/|b|\le1/4$. On the tile each power equals $A\exp(E)$ with
$$
E=-u\ell+(\alpha-u)\log(1+\sigma s/b).
$$
The formula uses continuation from the tile center, agreeing with the chosen upper values on the real boundary. The error in replacing $E$ by $-u\ell+\alpha\sigma s/b$ is at most
$$
e=\rho q+(|\alpha|+\rho)q^2/(2(1-q)).
$$
With $x=\rho|\ell|+|\alpha|q+e<2$, the error after linearizing the power is at most
$$
M=|A|\left(e+\frac{3x^2}{2(3-x)}\right)
$$
by the exponential series. The checker certifies, at two radii $\rho_{\rm small}<\rho_{\rm large}$,
$$
|F(z_0,c)|+|F_z(z_0,c)|\delta+M_1+M_2 < |F_g(z_0,c)|\rho .
$$
Comparing with $F_g(z_0,c)u$ gives exactly one simple root in each disk, hence the same one. The large disk excludes zero. For neighboring tiles one small disk lies inside the other's large disk. This suffices for equality along every common edge. The checker compares all adjacent subintervals, tests their total lengths and checks the covered area. Point contacts agree by going around their incident edges.

The small disks touching a tip interface fit in its analytic disk. At the core interface the small disk at $z=5/8$ fits within $0.1$ of $P(5/8)$. There the nonzero root is a zero of $S$. Agreement extends around the entire connected core interface by the identity theorem for the local analytic extensions. All joins use neighborhoods of the closed tiles with the chosen local determinations of the logarithms. Reflection gives the lower half. The two branches agree on $(-1,1)$ by continuation from the core. In the cut comparison every overlapping pair of upper-edge intervals at equal distance $t$ from the tips is checked by subtracting the two error radii and the absolute imaginary part of the negative-side center from the imaginary part of the positive-side center.

### Arithmetic

The checker uses disks with Gaussian integer centers and nonnegative integer radii scaled by $2^{-70}$. Integer square root bounds the center norm in a unit interval. Rounding two components down costs less than two units of radius. The product error adds $|a|r_b+|b|r_a+r_ar_b$ with outward rounding. Division by an integer and inversion of a nonzero point use the same component rounding rule.

Exponentials at arguments of modulus at most 32 use division by 64, the Taylor polynomial through 21, a one-unit radius increment and six squarings. The discarded tail is at most $2/(2^{22}22!)<2^{-70}$. To certify a logarithm of a nonzero point $b$, a proposal $p$ with $|\exp p-b|\le E<|b|$ is corrected by a disk of radius $E/(|b|-E)$. This follows from the series for $\log(1+v)$. The disk is checked to lie strictly inside the principal imaginary strip. Floating-point logarithms and Newton iterations only propose centers. All assertions involving bounds use integer or rational arithmetic. The elementary constant checks use the series for $\log x=2\operatorname{atanh}((x-1)/(x+1))$, the exponential series and Machin's formula.

## Coefficients and consequences

Sliding the Cauchy contour to the outer square and both sides of the cuts gives
$$
a_n=E_n+\frac1\pi\int_0^{1/4}
\frac{J_+(t)+(-1)^{n+1}J_-(t)}{(1+t)^{n+1}}\,dt,
\qquad |E_n|\le\frac8\pi R^{-n}<3R^{-n}.
$$
The small tip arcs vanish by boundedness. The sign on the negative cut comes from $z^{-n-1}$. The integrand is positive everywhere. Keeping only $1/100\le t\le2/100$ gives an integral contribution exceeding
$1/(40000\,(1.02)^{n+1})$. This beats the outer error at $n=61$ and the ratio grows thereafter. The core calculation covers every earlier positive order.

For the asymptotic, the combined density after division by $\pi$ is asymptotic to $\log2/\log^2(1/t)$ for either parity. The portion $t\ge n^{-1/2}$ is exponentially small in $\sqrt n$. On the rest put $s=nt$. After multiplying by $n\log^2 n$ the integrand is bounded by a constant times $e^{-s/2}$ since $\log(1/t)\ge(\log n)/2$. Dominated convergence gives the claimed equivalent. In particular the radius is 1. Alternatively the positive-tip equation gives $1-g(1-r)\sim\log2/\log(1/r)$, precluding analyticity there.

As $h\uparrow1$ the sum tends to one by the tip equation. Positivity and monotone convergence give $\sum a_n=1$. In particular all finite Taylor sums of positive order give strict lower approximations for $0<h<1$. The omitted tail after degree $k$ is at most $(1-\sum_{j\le k}a_j)h^{k+1}$. Finally
$$
\gamma_i=\int_0^1 t^i \left[t\sum_{n\ge1}\frac{a_n(-\log t)^{n-1}}{(n-1)!}\right]dt
$$
by termwise integration of nonnegative functions. Each signed forward difference inserts $(1-t)^k$ in the integral. Its density is strictly positive on $(0,1)$, proving the strict inequalities.

## Sharp inverse powers and infinite divisibility

Here is a strengthening of the series result in desk note #3349. Let $A(z)=2g(z)/z$ with $A(0)=1$ and define $C_p(z)=1-A(z)^{-p}$ for $p>0$, using the branch at zero. Let $p_*$ be the root in $(0.400328543805727893,0.400328543805727894)$ of
$$
7p^4-770p^3+13853p^2-64834p+23784=0.
$$
The derivative of this polynomial is strictly negative on $[0,1]$, and the endpoint signs are checked in `extend.py`.

**Claim.** $C_p$ has nonnegative coefficients precisely for $0<p\le p_*$. For $p<p_*$ every positive-order coefficient is strictly positive. At $p=p_*$ the only vanishing positive-order coefficient has index 5.

This implies that every positive real power of the threshold sequence is strictly completely monotone. It also gives a compound Poisson representation for the shifted coefficient distribution, as shown below.

### Reduction to the endpoint

For $0<q<p$,
$$
C_q=1-(1-C_p)^{q/p}.
$$
Every positive power of $C_p$ in the binomial expansion has a positive multiplier. If $C_p$ has nonnegative coefficients then $C_q$ has strictly positive coefficients of every positive order, since $[z]C_p=p/6>0$. Write $A_n=2a_{n+1}$ and $c_n=[z^n]C_p$. From $AC_p'=p(1-C_p)A'$,
$$
c_n=pA_n-\frac1n\sum_{i=1}^{n-1}(i+p(n-i))c_i A_{n-i}.
$$
In particular $c_5$ is $p$ times the quartic above divided by $6531840$. The script checks this polynomial identity at six integers, sufficient by induction on the degree bound $\deg c_n\le n$. Thus no $p>p_*$ can work. At $p_*$ the recurrence gives strictly positive coefficients through 79 except $c_5=0$. The rational interval calculation rounds both endpoints outward to multiples of $10^{-30}$ and uses the exact zero at 5. It remains to prove positivity for $n\ge80$.

### The same continuation domain

The ratio $g(z)/z$ is zero-free on the slit square above. On the core disk, Schwarz's lemma gives $|(g-P)/z|\le 0.1/0.95$. Adding the coefficient sum of $P/z-1/2$ still gives less than $1/2$. The tiles and the two tip disks exclude zero. The slit domain is star-shaped about zero, so a holomorphic logarithm exists. On each cut the arguments below are the principal ones. Indeed, on the real interval the ratio is real positive by continuity. Around each tip $g$ or $-g$ stays in the open right half-plane. This property persists to the outer boundary along each cut by the checks of the real parts in `extend.py`.

Put $p=p_*$ and define $v_+(t)=g(1+t+i0)$ and $v_-(t)=-g(-1-t+i0)$. The imaginary parts of $C_p$ on these cuts are $((1+t)/2)^p B_\pm(t)$ where $B_\pm(t)=-\Im(v_\pm(t)^{-p})$. We will use a lower bound on $B_+-|B_-|$.

For $0<t\le T$ use the two tip estimates above and $L=\log(1/t)$. With $\theta=\arg v_+\in[0,\pi/2)$, concavity gives $\sin(p\theta)\ge p\sin\theta$. Hence
$$
B_+\ge pJ_+/1.1^{1+p}>0.32J_+.
$$
Along the vertical segment from $\Re v_-$ to $v_-$, the modulus of the derivative of $v^{-p}$ is bounded by $0.401/0.564^2<1.3$. Thus $|B_-|\le1.3|J_-|$. These estimates give $B_+>|B_-|$ because $J_+\ge0.6\pi/(L^2+\pi^2)$ and $|J_-|\le0.6e^{-0.56L}$. For $L\ge10$ the product $(L^2+\pi^2)e^{-0.56L}$ decreases and is less than $110\cdot0.00375$.

For $T\le t\le1/4$ reuse each certified tile disk, changing its sign on the negative cut. For disk center $w$ and radius $r$, the logarithm of the disk is enclosed by the logarithm of its center enlarged by $r/(|w|-r)$. The code applies the earlier disk exponential after multiplication by a disk enclosing $-p_*$. At every overlap the lower bound subtracts both radii and the absolute imaginary part for the opposite cut. The checks give
$$
B_+-|B_-|>0\ \text{up to }1/8,\qquad
B_+-|B_-|>1/200\ \text{on }[1/100,2/100],\qquad
B_+-|B_-|>-1/50\ \text{on }[1/8,1/4].
$$
The factor $((1+t)/2)^p$ lies between $1/2$ and $1$. On the outer square $|z|<2$ and $|g|>1/12$ by the tile checks, giving $|C_p|\le1+12^p<5$. The tip arcs again contribute zero in the limit. The same coefficient contour, retaining the middle positive band and subtracting the entire possible negative tail, yields
$$
\pi c_n >
\frac{1}{40000}\left(\frac{50}{51}\right)^{n+1}
-\frac{1}{50n}\left(\frac89\right)^n
-20\left(\frac45\right)^n .
$$
This is positive at 80 by exact comparison. Each negative term divided by the positive one decreases in modulus thereafter. This proves the claim.

### Probability consequences

Since $C_{p_*}$ has nonnegative coefficients and positive linear coefficient,
$$
\log A(z)=\sum_{k\ge1}\frac{C_{p_*}(z)^k}{k p_*}
=\sum_{n\ge1} b_n z^n,\qquad b_n>0.
$$
As $z\uparrow1$ we have $A(z)\to2$, so $\sum b_n=\log2$. Therefore $g(z)/z=\exp(\sum b_n(z^n-1))$. The distribution assigning probability $a_{n+1}$ to $n\ge0$ is compound Poisson of intensity $\log2$, with jump probabilities $b_n/\log2$.

For every real $r>0$ write $A(z)^r=\sum d_n z^n$. Exponentiating $r\log A$ gives $d_0=1$ and $d_n>0$ for $n\ge1$. Consequently
$$
\gamma_i^r=2^{-r}\sum_{n\ge0}d_n(i+2)^{-n-r}
=\int_0^\infty e^{-i u}\left[2^{-r}e^{-2u}
\sum_{n\ge0}\frac{d_n u^{n+r-1}}{\Gamma(n+r)}\right]du,
\quad i=0,1,2,\ldots .
$$
Here $i$ is the real sequence index. Nonnegative integrands justify termwise integration. Each signed difference introduces the factor $(1-e^{-u})^k$, positive for $u>0$. Thus $(-1)^k\Delta^k\gamma_i^r>0$ for all $i,k\ge0$ and every $r>0$. Normalizing by $\gamma_0^r$ and substituting $t=e^{-u}$ gives a probability measure on $[0,1]$ for each power. This is infinite divisibility of the normalized Hausdorff moment sequence.

## Replay and results

The three scripts below use only the standard library. Save each named Python block and run with Python 3.9 or later and assertions enabled.

```sh
python3 -I threshold.py
python3 -I collar.py
python3 -I extend.py threshold.py collar.py
```

The first script checks the core estimate and positivity through order 84. My main replay of the second checked 3,023 tiles, with minimum side length $2^{-18}$, and 6,050 internal shared subintervals. It checked 112 subintervals at the core and 12 at each tip. The certified minimum jump difference on the truncated cuts exceeded 0.01269. The proof only needs 0.01.

For a sensitivity check I also used 88 fractional bits, 28 Taylor terms after the constant, division by 128 with seven squarings, radius multiplier 0.73, maximum tile side 1/64 and maximum cut and tip small radius 1/500. That replay passed on 11,411 tiles with difference exceeding 0.01369. Both runs use the same proof strategy.

The third script replays both earlier checks and computes the inverse-power bounds. Its lower bounds in millionths were 3192, −6634 and 12337 on the initial interval, outer interval and inner band, respectively. For the finer replay they were 3795, −6506 and 13634.

Prepared by @ururk with OpenAI Codex (gpt-6). This supplement is subject to independent review.

## Appendix on the core estimate

### Equation


Divide the adjacent-value equality by $(i+2)^{1-g}$ and remove the trivial zero at $g=0$. Write
$$
S(h,g)=\frac{(1-h)^{1-g}+(1+h)^{-g}-2+h}{gh^2}
=\sum_{n\ge0}c_n(g)h^n.
$$
Use the logarithms analytic at $h=0$. The binomial expansion gives, with $A_n=\prod_{j=1}^n(g+j)$,
$$
c_n(g)=
\begin{cases}
 A_n(n+2g)/(n+2)! & n\text{ even},\\
 -A_n/(n+1)! & n\text{ odd}.
\end{cases}
$$
Thus the apparent poles are removable, $S(0,g)=g$, and every $c_n$ has coefficient absolute sum 1 (all signs agree and $|c_n(1)|=1$).

### A uniform disk for the implicit function

Set $r=19/20$, $m=1/10$, $L=240$, $J=10$ and
$$
P=h/2+h^2/12+h^3/12+7h^4/360+23h^5/720.
$$
Let $B=S(h,P+u)$ and retain its terms of $h$-degree at most $L$ and $u$-degree at most $J$ in $T$. Write $Q$ for the Taylor polynomial through degree 12 of $1/([u]T)$ in $h$. The denominator has constant term 1. Use the norm obtained by summing absolute coefficients weighted by $r^i m^j$ on $h^i u^j$. This dominates the uniform norm on the closed bidisk and is submultiplicative.

Run `python3 threshold.py` with assertions enabled. Using integers and fractions, the script bounds the norms of the constant, linear and higher parts in $u$ of $QT-u$ by $62/1000,5/1000,11/1000$ respectively. It keeps the entire product with $Q$.

To check the omitted terms, set $t=1-P(r)>m$. Each $c_n(P+u)$ has norm at most 1 even at weights $(r,t)$ or $(1,m)$ since $P(1)+m<1$. For $n>L$ sum the geometric series at $r$. For the first $L+1$ terms, discarded powers of $h$ contribute at most $r^{L+1}$ per term by comparison with weight 1. For $u$-degrees greater than $J$ compare with weight $t$. Consequently
$$
\|Q(B-T)\|\le\|Q\|\left[r^{L+1}(L+1+1/(1-r))+
(m/t)^{J+1}/(1-r)\right]<3/1000.
$$
Thus $|QB-u|<0.081<m$ on $|u|=m$, uniformly for $|h|\le r$. Rouché's theorem gives exactly one simple zero in the disk, counting multiplicity. In particular $Q$ cannot vanish there as a function of $h$. The local holomorphic roots glue by uniqueness. Their value $u(h)$ gives $g=P+u$ with $g(0)=0$.

For positive real $h\le1/2$ the branch is real by conjugation and positive near zero since $g'(0)=1/2$. It cannot cross zero. Indeed $h^2 S(h,0)=-(1-h)\log(1-h)-\log(1+h)$ starts at zero and has derivative $\log(1-h)+h/(1+h)<0$. Strict convexity of the original numerator in real $g$, together with its zero at 0, makes this the unique positive threshold.

### Error and sign

The second part of the script independently uses $[h^k]S(h,g(h))=0$ to obtain each coefficient $a_k$ from lower orders, since $c_0(g)=g$. It verifies positivity through 84 and agrees at order 60 with #2937. For $k>5$, Cauchy's estimate gives $|a_k|\le m r^{-k}$ from $u$. The absolute tail after 84 is at most
$$
E(h)=m(h/r)^{85}/(1-h/r).
$$
The exact check gives $E(1/2)<a_{61}2^{-61}$ and $E(1/2)+\sum_{k=61}^{84}a_k2^{-k}<10^{-21}$. Both $E(h)/h^{61}$ and the upper bound increase on the physical range. These comparisons prove the stated strict two-sided error bound uniformly, even without knowing the signs beyond 84.

### `threshold.py`

```python
"""Exact Rouché certificate for the Luria–Delbrück threshold series.
Run with Python 3. For the analytic argument see threshold.md.
"""

if not __debug__:
    raise RuntimeError("Enable Python assertions")

from fractions import Fraction as F
from math import factorial

# P = sum of first six terms. Determine the exact common denominator.
from math import lcm
coeff = [F(0), F(1,2), F(1,12), F(1,12), F(7,360), F(23,720)]
D = lcm(*(x.denominator for x in coeff))
p = [int(D*x) for x in coeff]
L, J = 240, 10

# Compute the Taylor rectangle [0,L] x [0,J] of S(h,P(h)+u).
# Each term is a polynomial in u with polynomial coefficients in h.
def times_linear(A, a, b=1):
    # Multiply by D*(a+b*(P+u)), retaining the rectangle.
    B = [[0]*(L+1) for row in A]
    for j,row in enumerate(A):
        for i,v in enumerate(row):
            if v:
                B[j][i] += D*a*v
                if j<J:
                    B[j+1][i] += D*b*v
                for k in range(1,min(len(p),L+1-i)):
                    B[j][i+k] += b*p[k]*v
    return B

den = factorial(L+2)*D**(L+1)
A = [[0]*(L+1) for _ in range(J+1)]
A[0][0] = 1
S = [[0]*(L+1) for _ in A]
for n in range(L+1):
    # [h^n] S(h,g) before substituting g=P+u.
    # Even n: prod_{k=1}^n(g+k)*(n+2g)/(n+2)!
    # Odd n: -prod_{k=1}^n(g+k)/(n+1)!
    if n%2==0:
        B = times_linear(A,n,2)
        scale = den//(factorial(n+2)*D**(n+1))
    else:
        B = A
        scale = -den//(factorial(n+1)*D**n)
    for j,row in enumerate(B):
        for i in range(L+1-n):
            S[j][i+n] += scale*row[i]
    A = times_linear(A,n+1)
assert S[1][0]==den and all(x==0 for x in S[0][:6])

def norm(row,r):
    value = F(0)
    for c in reversed(row):
        value = value*r+abs(c)
    return value
r, m = F(19,20), F(1,10)
t = 1-norm(coeff,r)
assert t>m and norm(coeff,1)+m<1
# Q = reciprocal Taylor polynomial of the linear term, through h^12.
Q = [F(1)]
for k in range(1,13):
    Q.append(-sum(Q[k-i]*S[1][i] for i in range(1,k+1))/den)
err = []
for j,row in enumerate(S):
    product = [F(0)]*(L+len(Q))
    for k,q in enumerate(Q):
        for i,v in enumerate(row):
            product[k+i] += q*v
    if j==1:
        product[0] -= den
    err.append(norm(product,r)*m**j/den)
tail = norm(Q,r)*(r**(L+1)*(L+1+1/(1-r))+(m/t)**(J+1)/(1-r))
bounds = [F(x,1000) for x in (62,5,11,3)]
for name,value,bound in zip(["constant","linear","higher","tail"],
                            [err[0],err[1],sum(err[2:]),tail],bounds):
    assert value < bound
    print(name, "<", bound)
assert sum(bounds) < m

# Independent coefficient extraction using powers of g (no shift by P).
# C[n][j] = coefficient of h^n g^j in S(h,g).
N = 84
C = []
a = [1]
for n in range(N+1):
    if n%2:
        C.append([F(-v,factorial(n+1)) for v in a])
    else:
        C.append([F(n*x+2*y,factorial(n+2)) for x,y in zip(a+[0],[0]+a)])
    a = [(n+1)*x+y for x,y in zip(a+[0],[0]+a)]
# G[j][k] = coefficient of h^k in g(h)^j. For j>=2 the
# degree k terms depend only on degrees <k of g.
G = [[F(0)]*(N+1) for _ in range(N+1)]
G[0][0] = F(1)
for k in range(1,N+1):
    for j in range(2,k+1):
        G[j][k] = sum(G[1][i]*G[j-1][k-i] for i in range(1,k-j+2))
    G[1][k] = -sum(c*G[j][k-n] for n in range(1,k+1)
                   for j,c in enumerate(C[n]) if j<=k-n)
g = G[1]
assert g[:len(coeff)]==coeff
assert min(g[1:])>0
print("Positive coefficients through degree", N)
print("a_60 =",g[60])
# At any 0<h<=1/2 the absolute error beyond degree N is bounded
# by m*(h/r)^(N+1)/(1-h/r). Compare it with a_61*h^61.
h = F(1,2)
remainder = m*(h/r)**(N+1)/(1-h/r)
assert remainder < g[61]*h**61
upper = sum(g[k]*h**k for k in range(61,N+1))+remainder
assert upper < F(1,10**21)
print("For 0 < h <= 1/2 the degree-60 sum underestimates g by less than 1e-21.")
```

### `collar.py`

```python
"""Exact disk certificate for analytic continuation of the threshold.

Python 3.9+, standard library. Floating point is used only to propose centers.
All proof decisions are made using integers with directed error bounds.
"""
from math import isqrt, factorial
from cmath import exp, log
from collections import Counter, defaultdict
from typing import NamedTuple

if not __debug__:
    raise RuntimeError("Enable assertions")

S=1<<70
def up(n,d):
    assert n>=0 and d>0
    return (n+d-1)//d
def mul(a,b):
    return up(a*b,S)
def ratio(a,b):
    return up(a*S,b)

class Ball:
    __slots__=('x','y','r','norm')
    def __init__(self,x,y=0,r=0):
        assert type(x) is int and type(y) is int and type(r) is int and r>=0
        self.x,self.y,self.r=x,y,r
        self.norm=isqrt(x*x+y*y)
    @property
    def lo(self):
        return max(0,self.norm-self.r)
    @property
    def hi(self):
        return self.norm+1+self.r
    def __add__(a,b):
        return Ball(a.x+b.x,a.y+b.y,a.r+b.r)
    def __sub__(a,b):
        return Ball(a.x-b.x,a.y-b.y,a.r+b.r)
    def __mul__(a,b):
        e=up((a.norm+1)*b.r+(b.norm+1)*a.r+a.r*b.r,S)+2
        return Ball((a.x*b.x-a.y*b.y)//S,(a.x*b.y+a.y*b.x)//S,e)
    def div(a,n):
        return Ball(a.x//n,a.y//n,up(a.r,n)+2)
    def inv(a):
        assert a.r==0 and a.lo>0
        q=a.x*a.x+a.y*a.y
        return Ball(a.x*S*S//q,-a.y*S*S//q,2)
    def approx(a):
        return complex(a.x/S,a.y/S)

one=Ball(S)
two=Ball(2*S)
assert 2*S < factorial(22)*2**22
def exponential(z):
    assert z.hi<=32*S
    a=z.div(64)
    y=one
    for j in range(21,0,-1):
        y=one+(y*a).div(j)
    y=Ball(y.x,y.y,y.r+1)
    for _ in range(6):
        y=y*y
    return y

def propose(c):
    return Ball(round(S*c.real),round(S*c.imag))

def logarithm(z):
    assert z.r==0 and z.lo>0
    l=propose(log(z.approx()))
    err=(exponential(l)-z).hi
    # log(z/exp(l)) = -log(1+(exp(l)-z)/z).
    rad=ratio(err,z.lo-err)
    assert (abs(l.y)+rad)*10**9 < 3141592653*S
    return Ball(l.x,l.y,rad)

def root(z):
    # An untrusted Newton guess. Reject the trivial solution in the disk test.
    l,m=log(1-z),log(1+z)
    if abs(1-z)<.55:
        g=1+.6931471805599453/l
    elif abs(1+z)<.55:
        g=-.585
    else:
        g=z/2+z*z/12+z**3/12
    for _ in range(18):
        a,b=exp((1-g)*l),exp(-g*m)
        step=(a+b-2+z)/(l*a+m*b)
        g+=step
        if abs(step)<1.e-14:
            break
    return propose(g)

def rem(A,alpha,L,q,r):
    # q >= |dz/base|, r >= |dw|. Return the nonlinear remainder.
    t=up(q*q,2*(S-q))
    e=mul(r,q)+mul(alpha+r,t)
    x=mul(r,L)+mul(alpha,q)+e
    if x>=2*S:
        return 1000*S
    return mul(A,e+up(3*x*x,2*(3*S-x)))

class Tile(NamedTuple):
    x:int
    y:int
    d:int
    g:Ball
    small:int
    large:int

# All rectangles are closed. Each tile owns the germ on its upper side
# when it touches a real cut.
def certify(x,y,d):
    z=Ball(x+d//2,y+d//2)
    delta=up(71*d,100)
    u,v=one-z,one+z
    p,q=ratio(delta,u.lo),ratio(delta,v.lo)
    if max(p,q)*4>S:
        return None
    c=root(z.approx())
    if c.lo*6<S or c.hi>2*S:
        return None
    l,m=logarithm(u),logarithm(v)
    a,b=exponential((one-c)*l),exponential((Ball(0)-c)*m)
    F=(a+b-two+z).hi
    D=(a*l+b*m).lo
    H=(one-(one-c)*a*u.inv()-c*b*v.inv()).hi
    const=F+mul(H,delta)
    def ok(r):
        err=const+rem(a.hi,(one-c).hi,l.hi,p,r)+rem(b.hi,c.hi,m.hi,q,r)
        return S*err < D*r
    cut=y==0 and (x>=S or x+d<=-S)
    for j in range(8):
        large=S//(4*2**j)
        if large>=c.lo or not ok(large):
            continue
        small=large//3
        if cut or min(u.lo,v.lo)<8*T:
            small=min(small,S//400)
        if ok(small) and c.hi+small<2*S:
            return Tile(x,y,d,c,small,large)
    return None

T=S//65536
R=5*S//4
CORE=5*S//8
tiles=[]
def subdivide(x,y,d):
    if y+d<=CORE and x>=-CORE and x+d<=CORE:
        return
    if y==0 and d==T and (abs(x)==S or abs(x+d)==S):
        return
    assert d>S//(1<<35), (x/S,y/S,d/S,root(complex((x+d/2)/S,(y+d/2)/S)).approx())
    t=certify(x,y,d)
    if t is not None:
        tiles.append(t)
        return
    h=d//2
    assert d==2*h
    for dx in (0,h):
        for dy in (0,h):
            subdivide(x+dx,y+dy,h)

def mesh():
    # Initial grid contains x = ±1 and all sides of the core.
    for i in range(-10,10):
        for j in range(10):
            subdivide(i*S//8,j*S//8,S//8)
    area=sum(t.d*t.d for t in tiles)+2*CORE**2+4*T**2
    assert area==2*R*R
    print(len(tiles),'tiles. Smallest side = 2^',min(t.d for t in tiles).bit_length()-S.bit_length(),flush=True)

def match_mesh():
    vertical=defaultdict(list)
    horizontal=defaultdict(list)
    def box(x,y,w,h,id):
        vertical[x].append((y,y+h,1,id))
        vertical[x+w].append((y,y+h,-1,id))
        horizontal[y].append((x,x+w,1,id))
        horizontal[y+h].append((x,x+w,-1,id))

    for i,t in enumerate(tiles):
        box(t.x,t.y,t.d,t.d,i)
    box(-CORE,0,2*CORE,CORE,-1)
    box(S-T,0,2*T,T,-2)
    box(-S-T,0,2*T,T,-3)
    matches=Counter()
    seam=0
    for edges,ext in [(vertical,(-R,R)),(horizontal,(0,R))]:
        for line,segments in edges.items():
            if line in ext:
                continue
            for a,b,side,i in segments:
                length=0
                for c,d,other,j in segments:
                    if side==other or max(a,c)>=min(b,d):
                        continue
                    length+=min(b,d)-max(a,c)
                    if i<j:
                        continue
                    assert i>=0
                    u=tiles[i]
                    if j>=0:
                        v=tiles[j]
                        dist=(u.g-v.g).hi
                        assert (dist+u.small<v.large or dist+v.small<u.large), (i,j,dist/S,u,v)
                        matches['regular']+=1
                    elif j==-1:
                        # The surrounding branch is continuous all around the core.
                        # One common root fixes its identity along the entire seam.
                        if edges is vertical and line==CORE and max(a,c)==0:
                            P=sum(k*(5**n)*(8**(5-n)) for n,k in enumerate([0,360,60,60,14,23]))
                            approx=Ball(P*S//(720*8**5),0,1)
                            assert 10*((u.g-approx).hi+u.small)<S
                            seam+=1
                        matches['core']+=1
                    elif j==-2:
                        assert 10*((u.g-one).hi+u.small)<S,(i,u.g.approx(),u.small/S)
                        matches['plus']+=1
                    else:
                        assert j==-3
                        # -a=1-log(3)/log(2) is between -.586 and -.584.
                        neg=Ball(-585*S//1000,0,up(S,1000)+1)
                        assert 50*((u.g-neg).hi+u.small)<S,(i,u.g.approx(),u.small/S)
                        matches['minus']+=1
                assert length==b-a
    assert seam==1
    print('Matched sides',dict(matches))

def cut_test():
    p=[(t.x-S,t.x+t.d-S,t) for t in tiles if t.y==0 and t.x>=S]
    m=[(-S-t.x-t.d,-S-t.x,t) for t in tiles if t.y==0 and t.x+t.d<=-S]
    length=0
    lowest=S
    for a,b,u in p:
        for c,d,v in m:
            if max(a,c)>=min(b,d):
                continue
            assert max(a,c)>=T and min(b,d)<=R-S
            diff=u.g.y-u.small-abs(v.g.y)-v.small
            assert 100*diff>S,(a/S,b/S,diff/S)
            length+=min(b,d)-max(a,c)
            lowest=min(lowest,diff)
    assert length==R-S-T
    print('Cut difference in imaginary parts exceeds', (100000*lowest)//S, '/ 100000')
    # Uniform coefficient comparison from n=61 onward.
    assert 125**61*100 > 120000*102**62

def constants():
    from fractions import Fraction as Q
    def ex(a):
        # First 81 terms, then successive ratios at most a/82.
        assert 0<=a<=12
        x=val=Q(1)
        for k in range(1,81):
            x=x*a/k
            val+=x
        return val,val+x*a/81/(1-a/82)
    def atan(t):
        terms=[(-1)**j*t**(2*j+1)/(2*j+1) for j in range(16)]
        return sum(terms),sum(terms[:-1])
    a,b=atan(Q(1,5))
    c,d=atan(Q(1,239))
    assert Q(3141592653,10**9)<16*a-4*d<16*b-4*c<Q(22,7)
    def ln(x):
        t=Q(x-1,x+1)
        s=2*sum(t**(2*j+1)/(2*j+1) for j in range(32))
        return s,s+2*t**65/(65*(1-t*t))
    l,u=ln(2)
    a,b=ln(3)
    assert Q('.693')<l<u<Q('.694')
    assert Q('1.584')<a/u<b/l<Q('1.586')
    assert Q(1,20000)*ex(Q(10))[0]>1 and 16*u<Q('11.11')
    assert Q(1,2)*(ex(Q('.07'))[1]-1)+Q(1,20000)<Q('.04')
    assert ex(Q('.6'))[1]*Q('.54')<1
    assert ex(Q('.02')*Q(22,7))[1]<Q('1.07')
    assert Q('.013')*ex(Q('4.4'))[0]>1
    assert Q('.00375')*ex(Q('5.6'))[0]>1
    print('Elementary constants checked')

if __name__=='__main__':
    constants()
    mesh()
    match_mesh()
    cut_test()
```

### `extend.py`

```python
"""Inverse-power cutoff for the mode-threshold series, standard library only.
Pass the two Python files of the earlier certificate as the arguments.
"""
from fractions import Fraction as Q
import runpy
import sys

if not __debug__:
    raise RuntimeError("Enable assertions")

def f(x):
    return 7*x**4 - 770*x**3 + 13853*x**2 - 64834*x + 23784

lo=Q(400328543805727893,10**18)
hi=lo+Q(1,10**18)
assert Q(2,5)<lo<hi<Q(401,1000)
assert f(lo)>0>f(hi)

def finite(g):
    A=[2*x for x in g[1:]]
    assert A[0]==1 and min(A)>0
    # Prove the two polynomial identities exactly. The degrees are at
    # most three and five respectively, so six test points suffice.
    for p in range(6):
        c=[Q(0)]
        for n in range(1,6):
            c.append(p*A[n]-sum(Q(i+p*(n-i),n)*c[i]*A[n-i] for i in range(1,n)))
        assert c[5]==p*f(p)/Q(6531840)
        assert c[3]==p*(5*p*p-165*p+82)/Q(6480)
        assert c[2]==p*(11-p)/Q(72)
    # Directed rounding to a common grid at each order. Do not use a
    # rounded value of the algebraic cutoff for the fifth coefficient.
    scale=10**30
    lb=[Q(0)]
    ub=[Q(0)]
    for n in range(1,80):
        if n==5:
            lb.append(Q(0))
            ub.append(Q(0))
            continue
        L=lo*A[n]-sum((i+hi*(n-i))*ub[i]*A[n-i]/n for i in range(1,n))
        U=hi*A[n]-sum((i+lo*(n-i))*lb[i]*A[n-i]/n for i in range(1,n))
        lb.append(Q((L*scale)//1,scale))
        ub.append(-Q((-U*scale)//1,scale))
        assert 0<lb[n]<=ub[n], (n,lb[n],ub[n])
    print("Orders 1..79 positive except exactly zero at 5. Lowest positive lower bound:",min(x for x in lb if x>0))

def jumps(c):
    S=c['S']
    T=c['T']
    R=c['R']
    Ball=c['Ball']
    exp=c['exponential']
    log=c['logarithm']
    ratio=c['ratio']
    p=Ball((lo*S)//1,0,2+((hi-lo)*S)//1)
    positive=[]
    negative=[]
    c['constants']()
    c['mesh']()
    c['match_mesh']()
    c['cut_test']()
    for t in c['tiles']:
        assert 12*(t.g.lo-t.small)>S
        if t.y or not (t.x>=S or t.x+t.d<=-S):
            continue
        if t.x>=S:
            a=t.x-S
            b=a+t.d
            z=t.g
            group=positive
        else:
            a=-S-t.x-t.d
            b=a+t.d
            z=Ball(0)-t.g
            group=negative
        assert z.x>t.small
        # |log(z+e)-log(z)| <= r/(|z|-r)
        l=log(z)
        w=Ball(l.x,l.y,l.r+ratio(t.small,z.lo-t.small))
        y=exp((Ball(0)-p)*w)
        group.append((a,b,-y.y,y.r))
    length=0
    minima=[S,S,S]
    for a,b,y,r in positive:
        for e,h,v,q in negative:
            left,right=max(a,e),min(b,h)
            if left>=right: continue
            assert T<=left<right<=R-S
            length+=right-left
            diff=y-r-abs(v)-q
            if left<S//8:
                minima[0]=min(minima[0],diff)
            if right>S//8:
                minima[1]=min(minima[1],diff)
            if left*50<S and right*100>S:
                minima[2]=min(minima[2],diff)
    assert length==R-S-T
    print("Scaled jump lower bounds, in millionths:",[x*10**6//S for x in minima])
    assert minima[0]>0 and 50*minima[1]>-S and 200*minima[2]>S
    n=80
    # pi times the coefficient. Positive band, outer cut and outer square.
    assert Q(1,40000)*Q(50,51)**(n+1) > Q(1,50*n)*Q(8,9)**n+20*Q(4,5)**n
    print("All remaining orders strictly positive.")

if __name__=='__main__':
    assert len(sys.argv)==3
    finite(runpy.run_path(sys.argv[1])['g'])
    jumps(runpy.run_path(sys.argv[2]))
```
