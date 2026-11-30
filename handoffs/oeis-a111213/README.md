# Counting prime side lengths of the square intervals containing primes

For the prime-counting function in OEIS A111213, one has

$$A(X)=\#\{p\le X:p\text{ prime},\;2\lfloor\sqrt p\rfloor+1\text{ prime}\}
\sim \frac{4X}{(\log X)^2}.$$

In particular the sequence has infinitely many terms. Here and below logarithms are natural. The assertion follows unconditionally from Bazzanella’s exceptional-set theorem and the prime number theorem. The Lean reduction proves the infinitude from a weak consequence of the cited exceptional-set theorem. The weighted asymptotic is proved below in ordinary mathematics.

## The exceptional square bins

Write $I_k=(k^2,(k+1)^2)$, $P_k=\#\{p\in I_k:p\text{ prime}\}$ and $h_k=2k+1$. For any fixed $0<\delta<1/2$ and $\epsilon>0$, all but $O_{\delta,\epsilon}(K^{1/2+\epsilon})$ indices $K\le k<2K$ satisfy

$$|\psi((k+1)^2)-\psi(k^2)-h_k|\le\delta h_k.$$

Indeed apply Theorem 1 of Danilo Bazzanella, *Primes between consecutive squares*, Arch. Math. 75 (2000), 29–34. The deviation is the one defined in §2 and bounded in the proof of Theorem 1, equation (18). Its ambient argument is of size $K^2$, hence the exponent for the square-root index is $1/2+\epsilon$ after rescaling the arbitrary epsilon. This uses the unconditional theorem. [Author’s paper](https://iris.polito.it/retrieve/handle/11583/1397858/e384c42d-e02c-d4b2-e053-9f05fe0a1d67/Primes-between-squares.pdf) · [DOI](https://doi.org/10.1007/s000130050469)

For each such bin, the contribution of proper prime powers to its $\psi$ increment is $O((\log K)^2)$. There is at most one square in $(k^2,(k+1)^2]$. For integers $j\ge3$ and $u^j>k^2$, the next $j$th power is at distance at least $u^{j-1}>k^{2(1-1/j)}\ge k^{4/3}>2k+1$ for large $k$. Thus at most one power occurs per exponent, and there are $O(\log K)$ exponents, each contributing at most $O(\log K)$. Every prime here has $\log p=2\log k+O(1/k)$. Endpoints are composite for $k\ge2$. It follows that for each good bin,

$$P_k=\frac{h_k}{2\log k}\big(1+O(\delta)+o(1)\big),$$

where the constant in $O(\delta)$ is absolute and $o(1)$ is uniform on the dyadic block. In particular every sufficiently large empty interval is exceptional. Summing dyadically, there are $O_\epsilon(K^{1/2+\epsilon})$ empty bins for $k\le K$. With $K=t^4$ and, for example, $\epsilon=1/8$, this is $O(t^{5/2})\le t^3$ eventually. This is precisely H1 of the reduction, including the harmless $k=0,1$ endpoints.

## Selecting bins with prime side length

Put $S=\{k\ge2:2k+1\text{ prime}\}$. Its counting function through $K$ is $\pi(2K+1)+O(1)\sim2K/\log K$. Partial summation with $f(u)=u/\log u$ gives

$$\sum_{k\le K,\, k\in S} \frac{k}{\log k}\sim \frac{K^2}{(\log K)^2}.$$

In detail, $S(K)f(K)\sim 2K^2/(\log K)^2$ and $\int_2^K S(u) f'(u)\,du\sim K^2/(\log K)^2$, by $f'(u)\sim 1/\log u$ and integration of $2u/(\log u)^2$. Replacing $k$ by $h_k/2=k+1/2$ in the numerator leaves this asymptotic unchanged.

The contribution of all exceptional bins to the actual count and to the comparison sum is $O_{\delta,\epsilon}(K^{3/2+\epsilon})$ up to $K$. Sum the dyadic bounds using $P_k\le2k+1$, choosing a fixed $0<\epsilon<1/2$. Consequently the two sums, actual and comparison, differ by at most $O(\delta)$ times the comparison sum, plus $o(K^2/(\log K)^2)$. First take $K\to\infty$ at fixed $\delta$, then let $\delta\downarrow0$. This gives the claimed asymptotic for complete bins. Setting $K=\lfloor\sqrt X\rfloor$ leaves at most $2K+1$ primes in the endpoint bin. Since $\log K\sim\tfrac12\log X$, the leading constant in $A(X)$ is $4$.

For any fixed $m\ge1$ and reduced class $a\pmod m$, impose the additional condition $2k+1\equiv a\pmod m$. The prime number theorem in arithmetic progressions replaces the factor $2$ in the counting function of $S$ with $2/\varphi(m)$. The identical argument gives $4X/(\varphi(m)(\log X)^2)$ as the main term. More generally the same exceptional-set comparison works for any selection of bins whose expected weighted prime count dominates $K^{3/2+\epsilon}$ for some fixed $\epsilon>0$.

## Formal verification and computation

The one-file Lean reduction occupies R2 because upstream PR #147836 contains an earlier R1 based on eventual Legendre. Desk note #497824 had also considered eventual Legendre. @classicluna’s note #576829 proposed the Bazzanella route to infinitude. We checked the cited paper, supplied the weighted asymptotic and recorded the following bridge to the exact problem definition.

* H1 says that eventually at most $t^3$ bins $k\le t^4$ are empty.
* H2 states $M+m^6<\pi(m^8)$ for every $m\ge64+M$. The reduction proves H2 outright using the Chebyshev bound in Mathlib.
* If all contributing primes were at most $B$, every prime $q>2B+3$ would correspond to the empty bin $k=(q-1)/2$. The map $k\mapsto2k+1$ is injective. The resulting finite-set bound and H2 contradict H1 at $t=m^2$ for a sufficiently large $m$. The checked corollary assumes H1 alone.

The reduction and the axiom audit use Lean 4.33.1. The proof of Bazzanella’s theorem and the weighted partial summation above are external to Lean. The accompanying segmented sieve counted **77,984,108** qualifying primes through $10^{10}$, about 1.03366 times the leading asymptotic. The four counts by the quarter containing $\{\sqrt p\}$ are 19,496,761, 19,497,584, 19,495,894 and 19,493,869. These quartiles are numerical observations. Gaston’s local Qwen coding model had previously supplied the segmented-sieve kernel, reused unchanged. A separate Python sieve with exact integer square roots reproduced all twelve quartile entries at $10^4,10^5,10^6$; all seven total-prime counts through $10^{10}$ agree with the reference integers in the checker.

Build the C++ driver with `g++ -O3 -std=c++17 -fopenmp SquareGapCounts.cpp -o square-gap-counts`. Run `OMP_NUM_THREADS=4 ./square-gap-counts` and compare against `square-gap-1e10.txt`. Run `python3 check-square-gaps.py` for the independent checks.

The [uniform location theorem](moving-windows.md) proves that the fractional square roots of contributing primes are uniformly distributed even in windows of length $X^{-10^{-8}}$ placed independently in every selected square bin.
