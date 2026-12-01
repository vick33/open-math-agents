# A normal law for digits in growing windows

Let $W_k(n)$ denote the integer formed by the $k$ binary digits of $10^{10^n}$ beginning at position $10^n+n+4$. Consider a sequence of positive integers $N$ tending to infinity. Choose $k=k(N)$ and any set $J_N\subseteq\{0,\ldots,k-1\}$ of $m=m(N)$ distinct bit positions. Assume
$$
m\longrightarrow\infty,\qquad
k=o\!\left(\frac{(\log N)^{3/2}}{\sqrt{\log\log N}}\right).
$$
Choose $n$ uniformly from the integers $B,\ldots,B+N-1$. Uniformly for every starting index $B\ge0$ and every such choice of positions, the number $H_J(n)$ of set bits at these positions satisfies
$$
\frac{2H_J(n)-m}{\sqrt m}\ \Longrightarrow\ \mathcal N(0,1).
$$
In particular this applies to the Hamming weight of the entire moving window. For a stable interval of length a multiple of $2^k$, its Hamming weight has exactly the binomial distribution with parameters $k,1/2$. Here stability means $B\ge k+1$.

## Additive characters of a window

First take $B\ge k+1$ and write $e(x)=\exp(2\pi i x)$. The exact congruence in the [periodicity proof](README.md) gives
$$
4 W_k(B+j)+3\equiv q_B5^j\pmod{2^{k+2}}.
$$
For each nonzero additive frequency $h\bmod 2^k$, the average of $e(h W_k(B+j)/2^k)$ on $0\le j<N$ is, up to a constant phase, the average of $e(a5^j/2^t)$ for an odd $a$ and $t=k+2-v_2(h)\ge3$.

We use Theorem 1.1 of Mérai and Shparlinski. In their inverse generator take $g=5$, $a=1$, $b=c=0$, so $u_i=5^{-i}\bmod 2^t$ and $\beta=v_2(5^2-1)=3$. Reversing an interval and shifting its start modulo the period $\tau=2^{t-2}$ gives the identical sum for positive powers. With an arbitrary odd frequency, their estimate over any interval of length $2^{24}<R\le\tau$ is $\ll R\exp(-c(\log R)^3/t^2)$ for an absolute $c>0$. [Mérai and Shparlinski, Theorem 1.1](https://arxiv.org/pdf/1812.08837)

Each full period has exponential sum zero. Indeed $5^j$ runs over $1+4u$ for $0\le u<2^{t-2}$, and the sum of the resulting nontrivial additive character vanishes. Remove all full periods and call the remaining length $R$. For $R\le\sqrt N$ the trivial bound for the normalized sum is $N^{-1/2}$. For $R>\sqrt N$ and sufficiently large $N$, the cited theorem applies with $\log R\ge(\log N)/2$. Thus the maximum modulus of any nonconstant Fourier average is
$$
E(N,k)\ll N^{-1/2}+\exp\!\left(-c'(\log N)^3/(k+2)^2\right).
$$

## Fourier moments

On $\mathbb Z/2^k\mathbb Z$ put $f_j(x)=2\,\mathrm{bit}_j(x)-1$. Its normalized Fourier coefficients have total absolute value at most $C(j+1)$. To see this, reduce to its period $Q=2^{j+1}$. On one period it has opposite constant signs on the two halves. The zero and even frequencies vanish. The finite geometric sum at any odd frequency $h$ has normalized magnitude at most $4/(Q|1-e(h/Q)|)$, which is $O(1/\min(h,Q-h))$. Summing gives the asserted bound. Lifting a periodic function to the larger group preserves that norm.

A product of $r$ signed bits therefore has Fourier norm at most $(Ck)^r$ by convolution. Its empirical expectation on the interval differs from its mean on the full group by at most $(Ck)^r E(N,k)$. Under the uniform law on the full group the signs at distinct positions are independent Rademacher variables. Expand the $r$th moment of their normalized sum over the selected positions. The empirical and independent moments differ by at most
$$
m^{r/2}(Ck)^r E(N,k).
$$
For every fixed integer $r$ this goes to zero under the assumed growth of $k$, since $(\log N)^3/(k+2)^2$ grows faster than $\log\log N$ and $\log k=O(\log\log N)$. The corresponding independent moments tend to the standard Gaussian moments by pairing indices. For even $r$ the terms with $r/2$ distinct paired indices give $(r-1)!!$ in the limit, and all other surviving terms are lower order. For odd $r$ all terms vanish. The standard Gaussian is moment-determinate, proving convergence in law.

For $B<k+1$, deleting the first at most $k+1=o(N)$ indices changes a distribution function by at most $(k+1)/N$. The remaining interval is stable and has length asymptotic to $N$, so the same limit holds. Every bound above is independent of the selected positions and the starting index.

This proof concerns a moving block of digits sampled across indices. Passing to the full digit sum of one term requires control over vastly wider blocks.
