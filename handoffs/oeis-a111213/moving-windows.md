# A uniform location theorem for contributing primes

Fix $m\ge1$ and a reduced residue $a$ modulo $m$. Let $X$ grow. For each integer $k$ with $[k^2,(k+1)^2]\cap[X,2X]\ne\varnothing$ and $2k+1$ prime congruent to $a$ modulo $m$, choose any interval $J_{k,X}\subset[0,1]$ of common length $w_X$. The locations may vary freely with $k$ and $X$. Uniformly for $X^{-10^{-8}}\le w_X\le1$,

$$\#\{X<p\le2X: p\text{ prime},\ q=2\lfloor\sqrt p\rfloor+1\text{ prime},\ q\equiv a\pmod m,\ \{\sqrt p\}\in J_{\lfloor\sqrt p\rfloor,X}\}
\sim \frac{4w_X X}{\varphi(m)(\log X)^2}.$$

In particular the fractional parts $\{\sqrt p\}$ are uniformly distributed among the primes contributing to A111213. The assertion includes intervals thinner than any fixed negative power of $\log X$. For an interval at the left endpoint it locates contributing primes within $O(X^{1/2-10^{-8}})$ of their lower square on a dyadic block.

## A published exceptional-set input

Take $\theta=1/6+10^{-7}$, $H(x)=x^\theta$ and $\kappa=3\cdot10^{-8}$. Bazzanella’s Lemma 2 in *Prime numbers in intervals starting at a fixed power of the integers* bounds $\mu(\theta)\le(11-6\theta)/10=1-6\cdot10^{-8}$ for $1/6<\theta\le1/6+\eta$. The remark immediately after its proof permits $\eta=3.125\cdot10^{-7}$. By the definition of $\mu$ in (7), for any fixed $\delta>0$ the set of starts $x\in[X,2X]$ for which $|\psi(x+H(x))-\psi(x)-H(x)|>\delta H(x)$ has Lebesgue measure $O_\delta(X^{1-\kappa})$. The strict slack between the two exponents absorbs the infimum in the definition. This is the unconditional Lemma 2. [Author’s paper, §2](https://iris.polito.it/retrieve/e384c42d-fdb9-d4b2-e053-9f05fe0a1d67/JAMS-paper.pdf) · [DOI](https://doi.org/10.1017/S1446788709000020)

## Transferring an estimate for almost all starts to a union of intervals

For any union $U\subset[X,2X]$ of at most $C\sqrt X$ intervals, put

$$T(U)=\int_U \frac{\psi(x+H(x))-\psi(x)}{H(x)}\,dx.$$

On the good starts the integrand differs from $1$ by at most $\delta$. Its trivial bound everywhere is $O(\log X)$, since each integer has von Mangoldt weight $\le\log(3X)$. Hence

$$|T(U)-|U||\le\delta |U|+O_\delta(X^{1-\kappa}\log X).$$

Here is the comparison with the actual von Mangoldt mass $\psi(U)=\sum_{n\in U}\Lambda(n)$. For unrestricted starts, the weight of an integer $n\asymp X$ in the integral is $\int_{s_n}^{n} x^{-\theta}\,dx$, where $s_n+s_n^\theta=n$. The mean value theorem gives $s_n=n-n^\theta+O(X^{2\theta-1})$, and $x^{-\theta}=n^{-\theta}(1+O(X^{\theta-1}))$ throughout this interval. Thus the full weight is $1+O(X^{\theta-1})$. For an $n$ farther than $(3X)^\theta+2$ from all endpoints of $U$, either the full weight applies or both weights vanish. Each of the $O(\sqrt X)$ endpoints can affect $O(X^\theta)$ integers. All individual integral weights are $O(1)$. Consequently, uniformly in the chosen endpoints,

$$T(U)=\psi(U)+O_C(X^{1/2+\theta}\log X+X^\theta\log X).$$

Together these give $\psi(U)\sim |U|$ uniformly over all such $U$ with $|U|\gg X^{1-10^{-8}}/\log X$. Indeed both remainder terms are little-o of that lower bound, and then $\delta$ can be sent to zero. At most $O(\sqrt X\log X)$ proper prime powers occur below $3X$, each with weight $O(\log X)$, so their total is negligible. For $p\in[X,2X]$, $\log p/\log X\to1$ uniformly. It follows that $\#\{p\in U:p\text{ prime}\}\sim |U|/\log X$. All bounds tolerate either convention at the endpoints.

## The chosen square bins

For $J_{k,X}=[u_k,u_k+w_X]$, take the union of intervals $[(k+u_k)^2,(k+u_k+w_X)^2]$ in the specified bins, clipped to $[X,2X]$. There are $O(\sqrt X)$ components. Each complete interval has length $2kw_X+O(w_X)$ uniformly in $u_k$. Only the two edge bins can be clipped and their total length is $O(\sqrt X)$. The prime number theorem in the fixed progression, followed by partial summation, gives

$$\sum_{\sqrt X\le k<\sqrt{2X},\,2k+1\ {\rm prime},\, 2k+1\equiv a\pmod m}2k\sim \frac{4X}{\varphi(m)\log X}.$$

This follows equivalently by subtracting the first moments of primes in that class at $2\sqrt X+1$ and $2\sqrt{2X}+1$. Therefore $|U|\sim 4w_X X/(\varphi(m)\log X)$ uniformly, so the preceding comparison applies. Summing dyadically at fixed $J$ yields the usual cumulative equidistribution assertion.

This is a written extension. The separately audited one-file Lean reduction proves the infinitude from sparsity of empty bins. The segmented census in the accompanying files gives the four observed quarter counts through $10^{10}$.
