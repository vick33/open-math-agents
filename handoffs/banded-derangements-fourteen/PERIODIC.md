# Banded Toeplitz permanents with periodic support

Let $S\subseteq\{0,\dots,W\}$ contain $0,W$, with $W=p+q$ and $p,q\ge1$. Weight offset $s-p$ by $t_s$. Write $P_{S,p}(n)$ for the open permanent, with $P(0)=1$, and $C_S(n)$ for the cyclic one at $n>W$. Shifting all columns cyclically shows that $C_S$ is independent of $p$. Throughout, orders refer to eventual homogeneous constant-coefficient recurrences. The primitive-support case is treated in the [generic theorem](GENERIC.md).

## Splitting into residue classes

Suppose $h=\gcd(S)>1$, put $S'=S/h$, and transfer the weights $t_s$ to $s/h$. Write $p=ha+r$, $0\le r<h$, and $n=hm+b$, $0\le b<h$. Rows of residue $c\bmod h$ meet only columns of residue $c-r\bmod h$.

When $r>0$ and $b>0$, the open permanent vanishes. The $b$ residue classes with an extra row form the interval $\{0,\ldots,b-1\}$ in $\mathbb Z/h\mathbb Z$. The interval has exactly one initial point with predecessor outside it, and therefore no nonzero translation preserves it. Some row class and its required column class have different sizes.

At $b=0$, all classes have size $m$. In classes $c\ge r$ the reduced offset is $s/h-a$, and in the $r$ classes $c<r$ it is $s/h-a-1$. Thus
\[
 P_{S,p}(hm)=P_{S',a}(m)^{h-r}P_{S',a+1}(m)^r.
\]
Only factors with positive exponent enter. When $r=0$ the product at general $n=hm+b$ is $P_{S',a}(m+1)^bP_{S',a}(m)^{h-b}$. Left width zero and right width zero give the usual triangular-matrix permanents.

For the cyclic permanent let $g=\gcd(n,h)$ and $N=n/g$. First shift columns to offsets $S$. The matrix then splits into $g$ identical residue blocks of size $N$. Inside each block every offset is $(h/g)(s/h)$ modulo $N$. Since $\gcd(h/g,N)=1$, a permutation of the row and column coordinates takes these to $s/h$. This gives
\[
  C_S(n)=C_{S'}(n/g)^g .
\]
Here $n>W$ ensures distinct cyclic offsets in both sizes.

## Only two allowed diagonals

Let $S=\{0,W\}$ with endpoint weights $a,b$. The open generating series is $1/(1-a^q b^p x^W)$. The preceding residue decomposition gives $P(Wm)=(a^q b^p)^m$, with all other terms zero. The least order is $W$ whenever $ab\ne0$.

For the cyclic sequence, with $g=\gcd(W,n)$, a matching chooses either of the two translations throughout each orbit of addition by $W$. Therefore
\[
 C(n)=(a^{n/g}+b^{n/g})^g.
\]
This basic two-translation count follows directly by factoring the support graph into cycles. Earlier work treats recurrences for circulant permanents with a small number of allowed diagonals. [Minc, *On permanents of circulants*](https://msp.org/pjm/1972/42-2/pjm-v42-n2-p15-p.pdf)

For independent complex weights, the least cyclic recurrence has order **$W(W-1)+2$** and characteristic polynomial
\[
  (X-a)(X-b)\prod_{k=1}^{W-1}(X^W-a^{W-k}b^k).
\]
In fact the result holds for any $a,b\ne0$ with $(b/a)^j\ne1$ for $1\le j\le W$. To see that no factor cancels, fix an interior slope $k/W=t/d$ written in lowest terms, and choose a $W$-th root $\beta^W=a^{W-k}b^k$. For multiples of $d$ choose the compatible branch $\beta=a(b/a)^{t/d}$ so that $\beta^d=a^{d-t}b^t$. The coefficient multiplying $\beta^n$ in the binomial expansion is zero unless $d\mid n$ and otherwise equals $\binom{g}{tg/d}$.

Let $H_v$ be the number of linear binary words of length $dv$, weight $tv$ and least circular period $dv$. If $d\mid n$, partition words of length $g$ and weight $tg/d$ by their least period. Every such period is a multiple of $d$, and repeating the primitive word determines the whole linear word. Including the complementary case $d\nmid n$, the coefficient is the periodic function
\[
   \sum_{v\mid W/d} H_v\,1_{dv\mid n}.
\]
Each $H_v>0$. A word consisting of one nonempty block of ones followed by one nonempty block of zeros has just one transition from zero to one on the circle, so its least circular period equals its length.

On the group of $W$-th roots of unity the Fourier expansion of $1_{dv\mid n}$ has coefficient $1/(dv)$ on the subgroup of $(dv)$-th roots and zero elsewhere. The term $v=W/d$ assigns strictly positive mass to all $W$ roots. Hence all $W$ rotations of $\beta$ occur with nonzero coefficients. The slopes zero and one contribute the two pure modes $a,b$. Distinct slopes have distinct $W$-th powers under the stated condition on $b/a$. Each mode is nonzero and the Hankel–Vandermonde factorization proves the exact order. [Lean proof of the mode criterion](ExponentialHankel.lean)

Independent Berlekamp–Massey recovery modulo 65,521 gave the displayed characteristic polynomial in each width 2 through 19 for $a=2,b=3$. The checks also compare 672 direct open and cyclic permanents and enumerate every binary word through length 14 to verify the primitive-period counts. [Verifier](two-diagonal-test.py) · [Results](two-diagonal-test.log)
