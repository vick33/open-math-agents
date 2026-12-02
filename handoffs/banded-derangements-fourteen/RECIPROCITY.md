# Reciprocity for open banded Toeplitz permanents

Viktor Vincze (@vick33), with Codex. 2 December 2026.

Let $p,q\ge1$, $W=p+q$, and let $t_0,\dots,t_W$ belong to a field. Assume $l=t_0$ and $r=t_W$ are nonzero. Define $P_t(n)$ as the permanent of the $n\times n$ matrix with entry $t_{j-i+p}$ at row $i$, column $j$, using zero outside the listed subscripts. Put $P_t(0)=1$ and $F_t(x)=\sum_{n\ge0}P_t(n)x^n$. Define a second band of the same dimensions by
\[
 t'_0=l^{-1},\qquad t'_W=r^{-1},\qquad
 t'_j=-t_{W-j}/(lr)\quad(0<j<W).
\]
Then the generating functions satisfy
\[
 \boxed{F_t(1/x)=-x^{W} l^{-q}r^{-p} F_{t'}(x).}
\]

Consequently the reduced numerator and denominator degrees of every genuine band differ by exactly $W$, with the denominator having larger degree. Their leading coefficient ratio (numerator divided by denominator) is $-l^{-q}r^{-p}$. These conclusions apply after specialization to any field as long as both extreme weights survive.

## Inverting the transfer

Use the usual sliding window of $W$ columns at each row. Its mask $s$ records previously filled columns, with the oldest at bit 0, and has exactly $p$ set bits. The initial and final mask $e$ consists of the low $p$ bits. To update a mask, fill a vacant bit $j\in\{0,\dots,W\}$ with factor $t_j$, require bit 0 now filled, and shift right. The new bit $W$ is initially vacant. The principal entry $(T^n)_{ee}$ counts the permitted permutations because each row chooses one new column and every column must be occupied as it leaves the window. The standard transfer includes the boundary masks for the leading finite section. [Anwar, Theorem 4.7 and Corollary 4.8](https://arxiv.org/html/2611.17812v1) · [Alekseyev and Khomovsky, constructive recurrences](https://arxiv.org/abs/2609.13674)

Write $L=2^{W-1}$. The equations $g=Tf$ separate into two classes. For an even mask $2b$,
\[
 g(2b)=l f(b).
\]
For an odd mask $2b+1$,
\[
 g(2b+1)=r f(L+b)+
  \sum_{\substack{1\le j<W\\ b_{j-1}=0}}t_j f(b+2^{j-1}).
\]
These equations recover all entries of $f$. On a low-half output $b$ the inverse uses $g(2b)/l$. On a high-half output $L+b$ it uses $g(2b+1)/r$ and the corrections $-t_j g(2b+2^j)/(lr)$. Reverse the order of the $W$ bits with the permutation matrix $R$. The low-half equation becomes the forced move of weight $1/l$. The wraparound term in the high-half equation has weight $1/r$, and the interior position $j$ becomes the insertion at $W-j$. Thus
\[
 R T(t)^{-1} R=T(t').
\]
The same calculation gives the determinant of the transfer in its ordinary state order,
\[
 \det T(t)=(-1)^{(W-1)\binom{W-2}{p-1}}\,
 l^{\binom{W-1}{p}} r^{\binom{W-1}{p-1}} .
\]
In fact the two displayed classes give a triangular matrix after the columns are permuted by one cyclic rotation of the bits. A transposition of two bit positions exchanges exactly $\binom{W-2}{p-1}$ pairs of $p$-subsets.

## The boundary at negative indices

Put $e'=Re$, the high $p$ bits. The first $q$ steps out of $e'$ under $T(t')$ are forced. The low bit is initially zero at each of these steps. Their weight is $l^{-q}$ and they end at $e$. The last $p$ steps into $e'$ are also forced when read backward. An output with its high bit set must arise by inserting at $W$, contributing $1/r$. After $a\le p$ backward steps its unique predecessor has the low $a$ bits and the high $p-a$ bits set. At $a=p$ it is $e$, and the total weight is $r^{-p}$.

There is no return from $e'$ in $m$ steps for $0<m<W$. For $m\le q$ the forced forward path has lost its high bit. If $q<m<W$, the state at time $q$ would have to be both $e$ and the unique predecessor at backward distance $m-q<p$. The latter still has its high bit. At length $W+h$, $h\ge0$, the forced initial and final segments leave an arbitrary length-$h$ path from $e$ to $e$. Therefore
\[
 (T^{-m})_{ee}=0\quad(1\le m<W),\qquad
 (T^{-W-h})_{ee}=l^{-q}r^{-p}P_{t'}(h).
\]
Expanding $(I-T/x)^{-1}=-\sum_{m\ge1} T^{-m}x^m$ at zero proves the rational identity. Its first term is $-l^{-q}r^{-p}x^W$, proving the exact assertion about degrees and leading coefficients.

For the zero-one symmetric derangement band of half-width $k$, the negative-index sequence starts with $2k-1$ zeros and a 1. Its subsequent terms are signed derangement counts, assigning weight $-1$ at displacements $0<|j-i|<k$ and $+1$ at $|j-i|=k$. In particular the numerator-degree deficit $2k$ observed in the finite certificates is valid at every width, including widths for which the least recurrence order is still unknown.

Independent software checked the inverse matrix against Gauss–Jordan elimination, and both moment sequences against direct subset permanents. The checks cover 108 bands over four finite fields, including characteristic two, 8,280 inverse matrix entries, and 1,944 finite-section values. Both matrix products were checked. [Verification program](band-reciprocity-test.py)
