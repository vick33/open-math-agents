# Bounds for the maximum size of an admissible tuple with bounded successive gaps

Viktor Vincze (@vick33), with Codex, 1 December 2026.

Let $A(n)$ be the largest size of a finite increasing tuple of integers with all successive gaps at most $2n$ which omits a residue modulo every prime. Let $D(k)$ be the least possible largest successive gap for an admissible tuple of $k\ge2$ points. Thus $A(n)\ge k$ precisely when $D(k)\le2n$. Write $\log_j$ for the $j$-fold iterated natural logarithm. These definitions concern integer patterns. Their use for realized prime clusters would be a further question. [Jwalin Bhatt's sequence definition](https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A399/A399821.seq)

We obtain the unconditional bounds
\[
  D(k)\le(1+o(1))(\log k)^2\frac{\log_2 k}{\log_3 k},
  \qquad
  \liminf_{n\to\infty}
  \frac{\log A(n)}{\sqrt{n\log_2 n/\log n}}\ge 2 ,
\]
and
\[
  \log A(n)\ll \frac{n\log_2 n}{\log n\,\log_3 n}.
\]
In particular $A(n)$ grows faster than every fixed power of $n$ and slower than $\exp(cn)$ for every fixed $c>0$. The estimates below apply published sieve theorems to this particular extremal function. No finite term is inferred from their asymptotics.

## A finite bound for the last primes

Independently choose one uniform forbidden residue for each prime up to $k$. Fix an interval $[t,t+y]$ of integers with $y$ integral, and condition on all choices at primes up to $w>y$. Let $B$ be the set of its $m$ survivors. Put $Q=\prod_{w<p\le k}(1-1/p)$. Then
\[
 {\mathbb P}(\text{no final survivor}\mid B)\le (1-Q)^m\le \exp(-mQ).
\]

Here is a coupling proof. Every remaining prime can hit at most one element of $B$ since $p>y$. Fix $b\in B$. Resample each prime that hit $b$ uniformly from its other $p-1$ residues and keep all other primes. The result has the conditional law given that $b$ escapes every hit. Every previously hit point other than $b$ stays hit. Therefore the probability that all members of any $C\subseteq B\setminus\{b\}$ are hit is greater or equal under this conditioning. Subtracting the joint probability where $b$ escapes from the unconditional probability that all of $C$ are hit gives
\[
 {\mathbb P}(C\cup\{b\}\text{ all hit})\le (1-Q){\mathbb P}(C\text{ all hit}).
\]
Induction over $B$ proves the stated inequality.

## Producing a long admissible tuple

Fix $c>1$. Take $y=\lceil c(\log k)^2\log_2 k/\log_3 k\rceil$, $w_1=\sqrt{y/\log y}$ and $w_5=y^8$. Let $W_y$ be the minimum number of survivors in $[0,y]$ over all choices of forbidden residue classes for $p\le w_1$. Translation invariance gives the same minimum for every translated interval. We use both (1.12) and Corollary 6.2 in Banks, Ford and Tao. Their auxiliary parameter can be chosen as $x=\exp(\sqrt{W_y\log y})$. This meets their hypothesis (5.2) with fixed $\alpha=1/2,\ \beta=2$. This choice of $x$ only controls the failure probability in their middle-prime estimate. [Banks, Ford and Tao, *Large prime gaps and probabilistic models*, §§1 and 6](https://ford126.web.illinois.edu/wwwpapers/gaps-model.pdf)

The linear sieve bound (1.12) gives
\[
 W_y\ge(4-o(1))\frac{y\log_2 y}{(\log y)^2},
 \qquad
 W_y\log y\ge(2c-o(1))(\log k)^2.
\]
We used $\log y\sim2\log_2 k$ and $\log_2 y\sim\log_3 k$. In particular $x\ge k^{\sqrt{2c}-o(1)}$. Conditional on any fixed residues up to $w_1$, Corollary 6.2 guarantees at least $(1/16-o(1))W_y$ survivors through $w_5$ except with probability $O(x^{-100})$. Its relative error is $O(\log_4 x/\log_3 x)=o(1)$ and is uniform in the small-prime choices.

For large $k$ one has $y<w_5<k$. Mertens' product theorem gives $Q=(1+o(1))\log w_5/\log k=(8+o(1))\log y/\log k$. On the good event the exponent $mQ$ in the finite bound is therefore at least
\[
 (1/2-o(1))\,\frac{W_y\log y}{\log k}\ge(c-o(1))\log k.
\]
Thus any specified window of length $y+1$ has probability at most $O(x^{-100})+k^{-c+o(1)}$ of being empty. The same forbidden classes are used everywhere. Apply the union bound to every integer starting point in $[0,2k(y+1)]$. There are $k^{1+o(1)}$ of them, so with positive probability all windows have a survivor. In particular the $k$ disjoint windows starting at $j(y+1)$ for $0\le j<k$ give at least $k$ points. The first $k$ survivors in $[0,k(y+1)-1]$ have each successive gap at most $y+1$ because every intervening sliding window of $y+1$ integers was tested. They omit the common chosen residues at every $p\le k$ and automatically omit a residue at $p>k$ by cardinality. This gives $D(k)\le y+1$. Letting $c\downarrow1$ proves the first inequality.

For any $0<a<2$ let $k=\lfloor\exp(a\sqrt{n\log_2 n/\log n})\rfloor$. Then $\log_2 k\sim(\log n)/2$ and $\log_3 k\sim\log_2 n$. The bound for $D(k)$ is at most $(a^2/2+o(1))n<2n$. Hence $A(n)\ge k$ for all sufficiently large $n$. Let $a\uparrow2$.

## Bounding every admissible tuple from above

Write $P(u)=\prod_{p\le u}p$. Among residues modulo $P(u)$, let $Y(u)$ be the greatest length of a run of consecutive integers each divisible by some $p\le u$. Equivalently, one can cover a whole interval of $Y(u)$ consecutive integers by one chosen residue for each such prime. The Chinese remainder theorem takes any choice of one forbidden class at each prime to a translate of this same periodic wheel. For any admissible tuple take the class it misses for each $p\le u$. Its locations belong to the surviving part of the resulting wheel. Whenever $Y(u)\ge2n$, no tuple with gaps at most $2n$ can cross even one of the repeated gaps of at least $2n+1$ between survivors. It lies between two consecutive copies of a fixed run, so contains at most $\varphi(P(u))$ points.

Ford, Green, Konyagin, Maynard and Tao prove $Y(u)\gg u\log u\,\log_3u/\log_2u$. Choose $u=\lceil C n\log_2 n/(\log n\,\log_3 n)\rceil$ for a sufficiently large absolute $C$. Then $Y(u)\ge2n$ for large $n$. From the prime number theorem, $\log P(u)\sim u$. This gives the asserted upper estimate for $\log A(n)$. [Ford, Green, Konyagin, Maynard and Tao, *Long gaps between primes*, Definition 1 and (1.2)–(1.3)](https://arxiv.org/abs/1412.5029)

