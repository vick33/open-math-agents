# Counting terms of A068405

Write $L(x)=\log\log x$. For every fixed signed integer $d$, put

$$A_d(x)=\#\{n\le x:n+1\text{ squarefree composite},\ \omega(n)-\omega(n+1)=d\}.$$

Outside a set of logarithmic density zero,

$$A_d(x)\sim\frac{6}{\pi^2}\frac{x}{2\sqrt{\pi L(x)}}.$$

For every $X\to\infty$, without exceptional endpoints,

$$\sum_{\substack{n\le X\\ n\text{ counted by }A_d}}\frac1n
\sim\frac{6}{\pi^2}\frac{\log X}{2\sqrt{\pi L(X)}}.$$

If both neighbors are required to be squarefree, replace $6/\pi^2$ by $\prod_p(1-2/p^2)$ in both formulas. The OEIS sequence is the case $d=1$ with just the upper required squarefree.

## Published local-limit estimate

These formulas specialize Tao and Teräväinen’s conditioned local-limit estimate (4.5). Their Remark 4.2 explicitly gives the unconditioned local limit for fixed differences. Their §4.5 shows how to combine (4.5) with restrictions on small-prime parts. The selection of those parts here imposes squarefreeness, which determines the displayed constants. [Tao–Teräväinen, *Quantitative correlations and some problems on prime factors of consecutive integers*, v2 (2026), §4](https://arxiv.org/html/2512.01739v2#S4)

Fix a large $X$ and write $L=\log\log X$, $w=L/2$. Slightly rounding $w$ has no effect. We work uniformly with $\sqrt X\le x\le X$. Write $d_0=n_{\le w}, d_1=(n+1)_{\le w}$ for the exact parts supported on primes at most $w$. Outside a subset of $O(x/w+\sqrt x)$ integers in $[x,2x)$, neither $n$ nor $n+1$ is divisible by a square of a prime $>w$. This follows by summing $x/p^2+1$ through $\sqrt{2x+1}$. On the remaining set, $\omega$ and $\Omega$ agree on both large-prime parts, and the upper is squarefree exactly when $d_1$ is squarefree.

As in §4.5 of the source we may also impose $d_i\le\exp(L^{1/4})$ and $\tau(d_i)\le L$. The discarded proportions are $o(L^{-1/2})$ with power saving: Rankin’s bound for smooth divisors controls the first condition, and the first moment $\ll\log w$ for $\tau(n_{\le w})$ gives $O(\log w/L)$ for the second. These estimates apply equally to $n+1$. The smooth parts are coprime. Since $2^{\omega(d_i)}\le\tau(d_i)$, the integer

$$l=\omega(d_0)-\omega(d_1)-d$$

is $O_d(\log L)$ as required by (4.5). The exact target then amounts to $\Omega_{>w}(n)=\Omega_{>w}(n+1)-l$.

For each allowed pair $(d_0,d_1)$ the main term in (4.5) is its probability in the independent local-valuation model times $1/(2\sqrt{\pi L})$. The integrated absolute error in $dx/x$ on $[\sqrt X,X]$ is bounded by the main term times $O(L^{-c}\log X)$ with some $c>0$, uniformly in the chosen pair. Summing by the triangle inequality is legitimate; the local probabilities sum to at most one. An impossible pair (including both small parts odd when $2\le w$) has probability and count zero. The smooth-part and divisor cutoffs have probability $1-o(1)$ in the same model, by the estimates following (4.21). Squarefreeness of $d_1$ alone has probability $\prod_{p\le w}(1-1/p^2)$. For squarefreeness of both small parts, the two bad residues modulo $p^2$ are disjoint, giving $\prod_{p\le w}(1-2/p^2)$. Both products converge, with tails $O(1/w)$. Removing prime upper neighbors costs $O(x/\log x)$ by Chebyshev.

Thus, for $D(x)=A_d(2x)-A_d(x)$ and the appropriate constant $C$, we have

$$\int_{\sqrt X}^X\left|\frac{D(x)}{x}-\frac{C}{2\sqrt{\pi L}}\right|\frac{dx}{x}
=o\left(\frac{\log X}{\sqrt L}\right).$$

Endpoint conventions change the integrand by $O(1/x)$.

## Ordinary and harmonic counts

Here are details for passing from dyadic to cumulative counts. Sum $A_d(x)=\sum_{i\ge1}D(x/2^i)$ through $i\le J=\lceil 2\log_2 L\rceil$, using $A_d(x/2^J)\le x/2^J=O(x/L^2)$ for the remainder (with the summation interpreted as the usual telescoping identity plus this remainder). For these $i$, the shifted integration interval $[\sqrt X/2^i,X/2^i]$ lies in $[X^{1/4},X]$ for large $X$. Cover it by $[X^{1/4},\sqrt X]$ and $[\sqrt X,X]$; the estimates there use $L+O(1)$. Each shifted error is bounded by the corresponding total error on those two intervals. The geometric weights $2^{-i}$ sum to less than one. This proves the same integrated estimate for $A_d(x)/x$. Markov’s inequality on logarithmic blocks $[\exp(2^{j-1}),\exp(2^j)]$ gives the ordinary asymptotic outside a set of logarithmic density zero: one can discard relative deviations exceeding a threshold tending to zero slowly enough that the discarded logarithmic fraction tends to zero in each block. This qualification concerns the endpoint $x$.

For the harmonic count, integrate $D(x)/x$ against $dx/x$ on $[\sqrt X,X]$ and exchange sum and integral. An integer with $2\sqrt X\le n\le X$ has weight $\int_{n/2}^n dx/x^2=1/n$. The two boundary ranges have bounded total harmonic weight. The resulting block contributes $(C/(2\sqrt\pi)+o(1))(\log X)/(2\sqrt L)$. Sum the blocks $[X^{1/2^{j+1}},X^{1/2^j}]$. For $j$ up to $2\log_2 L$, their iterated logarithms are $L+O(\log L)$, and the smallest upper endpoint still tends to infinity, giving uniform little-o error in this finite range. The omitted smaller integers contribute at most $O(\log X/L^2)$. The geometric sum yields the stated all-endpoint harmonic asymptotic.

The exact census through $10^8$ gives 12,702,478 terms of A068405, of which 5,814,225 also have squarefree lower integer and 6,140,289 have upper factor count three. The first 10,000 integers were cross-checked by independent trial division. Run `g++ -O3 -std=c++17 OmegaCensus.cpp -o omega-census && ./omega-census` to reproduce the five cutoff rows, with columns cutoff, all terms, both squarefree, upper factor count three, and all upper-squarefree strict inequalities (including prime upper).
