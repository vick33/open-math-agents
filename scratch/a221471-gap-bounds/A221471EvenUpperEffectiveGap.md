# An effective upper bound for even-index Lucas square gaps

Viktor Vincze (@vick33), with Codex, December 2026.

Let $L_0=2$, $L_1=1$, and $L_{n+2}=L_{n+1}+L_n$. Suppose $i>j\ge1$, with $i$ even, and either $L_i-L_j$ or $L_i+L_j$ is a square. Then the gap $d=i-j$ satisfies
\[
 d<12+\sqrt{144+12i}.
\]
In fact, writing $i=2u$ and $k=\lfloor u/d\rfloor$, every solution has $k\ge1$ and $d<24(k+1)$. This proof is elementary and effective. It sharpens the earlier asymptotic bound for an even upper index and odd lower index, and applies to either sign for every positive lower index. [Earlier Lucas gap result](https://github.com/vick33/open-math-agents/blob/ab1293dfa91b1014c957e4744ee04d2ac2dc8760/scratch/a221471-gap-bounds/A221471SublinearGap.md)

Ribenboim previously classified same-parity square sums and differences in this sequence. The opposite-parity difference sector is the one relevant to the remaining A221471 problem. [Ribenboim, *Binary recurring sequences and powers, II*, (5.9)](https://publi.math.unideb.hu/paper/512/download/10_5486_PMD_1999_1988.pdf#page=18)

## Setup

Put $\alpha=(1+\sqrt5)/2$, $\beta=-1/\alpha$. Then $L_v=\alpha^v+\beta^v$ for every nonnegative integer $v$. Let $\sigma\in\{-1,1\}$, and suppose $M=\sqrt{L_{2u}+\sigma L_j}$ is a nonnegative integer.

If $k=0$, then $j<u$. From $L_{2u}=L_u^2-2(-1)^u$ we have $M^2=L_u^2+e$ with $e=\sigma L_j-2(-1)^u$. Necessarily $u\ge2$ because $j$ is positive. For $u=2$ the values are 6 and 8. For $u=3$ they are 15, 17, 19, and 21. For $u\ge4$, $L_j$ is either $1$ or at least $3$, so $e\ne0$, and
\[
 |e|\le L_{u-1}+2\le L_u<2L_u-1
\]
using $L_{u-2}\ge3$ and $L_u>1$. Thus $M^2$ lies strictly between consecutive squares in every $k=0$ case.

Assume $k\ge1$, so $j=2u-d\ge u$. Write $u=kd+r$ with $0\le r<d$ and put $t=\alpha^{-d}$. Let $c_h$ be the coefficients of $(1+\sigma x)^{1/2}$ at zero, so $c_0=1$, and write $A_h=|c_h|$. For $h\ge1$ the Catalan formula gives $A_h=2^{1-2h}\frac1h\binom{2h-2}{h-1}$, with the factor $\frac1h\binom{2h-2}{h-1}$ a positive integer. The coefficient ratio is
\[
 \frac{A_{h+1}}{A_h}=\frac{2h-1}{2h+2}\in[1/4,1).
\]
In particular $A_h\le1$. The binomial series and the exact Lucas formula give
\[
 M=\sum_{h\ge0}c_h\alpha^{u-hd}+E,\qquad
 |E|\le4\alpha^{-2u}\le4t^2.
\]
Indeed the difference in the two radicands is $\beta^{2u}+\sigma\beta^j$ with magnitude at most $\alpha^{-2u}+\alpha^{-j}$. Since $\sqrt{1+\sigma t}>1/2$, rationalizing the difference between the two square roots bounds its magnitude by $2(\alpha^{-3u}+\alpha^{-u-j})$.

Suppose for contradiction that $d\ge24(k+1)$. Set $n=k+1$, $D=4^n$, $R=6n$. For every $h\le k+1$, $Dc_h$ is an integer and $A_h\ge1/D$. We will use
\[
 8D\alpha^{-R}<1,\qquad 1600D^2t<1,\qquad 24D^2<\alpha^{d-2R}.
\]
All follow directly from $n\ge2$, $\alpha^6>(8/5)^6>16$, and $d\ge24n$.

## Remainders near either endpoint

First suppose $0<r\le R$ or $0<d-r\le R$. Choose $\ell=k$ in the first case and $\ell=k+1$ in the second, and set $e=u-\ell d$. Thus $0<|e|\le R$. Define the rational number
\[
 Q=\sum_{0\le h<\ell}c_h L_{u-hd}.
\]
All the indices in $Q$ are positive. Replacing $\alpha^v$ by $L_v$ in this sum costs at most $\alpha^{-d+|e|}/(1-t)$, by the conjugate powers. Dropping the terms after $\ell$ also costs at most $\alpha^{-d+|e|}/(1-t)$. Including $E$ gives
\[
 |M-Q-c_\ell\alpha^e|\le8\alpha^{-d+|e|}<1.
\]
But $\zeta=D(M-Q-c_\ell\alpha^e)$ is a nonzero algebraic integer in $\mathbb Z[\alpha]$. Negative exponents are allowed since $\alpha$ is a unit. The two conjugates of $\alpha^e$ have different magnitudes, so $\alpha^e$ is irrational and $\zeta\ne0$. At the other real embedding,
\[
 |\zeta'|\le D(|M-Q|+A_\ell|\beta^e|)\le3D\alpha^{|e|}.
\]
The norm $\zeta\zeta'$ is a nonzero integer. Thus $|M-Q-c_\ell\alpha^e|\ge 1/(3D^2\alpha^{|e|})$, contradicting $24D^2<\alpha^{d-2R}$.

If $r=0$, use instead
\[
 Q=\sum_{0\le h<k}c_h L_{u-hd}+c_k.
\]
The leading contributions to $M-Q$ are $-(-1)^d c_{k-1}t$ from the conjugate power at index $d$, and $c_{k+1}t$ from the first omitted term. The remaining contributions have total magnitude at most $8t^2$, by summing two geometric tails starting at $t^2$ and including $E$. Since $A_{k-1}>A_{k+1}$, the leading coefficient is nonzero and is a multiple of $1/D$. It follows that $0<|M-Q|\le8t<1/D$, which is impossible since $DQ$ and $DM$ are integers.

## Interior remainders

It remains to consider $R<r<d-R$. Now use
\[
 Q=\sum_{0\le h\le k}c_h L_{u-hd}.
\]
The two geometric tails from conjugate and omitted terms give $|M-Q|\le8\alpha^{-R}<1/D$. To rule out equality, the leading contributions to $M-Q$ have magnitudes
\[
 A=A_k\alpha^{-r},\qquad B=A_{k+1}\alpha^{r-d}.
\]
Put $h=2r-d$. Then $B/A=\alpha^h(2k-1)/(2k+2)$. This gives the following separations.

- If $h\le-1$, the ratio is less than $5/8$.
- If $h=0$, the ratio is $1-3/(2k+2)$, with $3/(2k+2)\ge1/D$.
- If $h=1$ and $k\le2$, it is at most $\alpha/2<13/16$. For $k\ge3$ it is at least $5\alpha/8>101/100$, since $\alpha>1617/1000$.
- If $h=2$ and $k=1$, it is $\alpha^2/4<169/256$. For $k\ge2$ it is at least $\alpha^2/2>32/25$.
- If $h\ge3$, it is at least $\alpha^3/4>101/100$.

In every case $|A-B|\ge\max(A,B)/(200D)$, which also bounds from below the magnitude of the signed sum of the two leading contributions.

The preceding conjugate terms contribute at most $2t\alpha^{-r}\le2DtA$, and the subsequent omitted terms contribute at most $2tB$, using $A_h$ decreasing for $h\ge1$. Finally $|E|\le4t^2\le4DtA$ since $A\ge t/D$. The total error after the leading pair is at most $8Dt\max(A,B)<\max(A,B)/(200D)$. Thus $M-Q$ is nonzero even though $|M-Q|<1/D$, a final contradiction.

Consequently $d<24(k+1)\le24(u/d+1)$. Multiplying by $d$ and solving the quadratic gives the claimed bound. Together with the lower bound in the earlier result, any infinite family of opposite-parity differences in the even-upper-index sector would have gaps between a positive constant times $\log i$ and $12+\sqrt{144+12i}$.

## The lower index zero

For $j=0$ and $u\ge1$, the square cases are precisely $L_{2u}+(-1)^u L_0=L_u^2$. The other sign differs from $L_u^2$ by $4$ in magnitude, which lies between consecutive squares for $u\ge2$ because $L_u\ge3$. At $u=1$ the two values are $1$ and $5$.

