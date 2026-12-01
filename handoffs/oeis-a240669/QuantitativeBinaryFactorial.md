# Quantitative sign balance for the exponent of 2 in a factorial

Let $s(n)$ be the sum of the binary digits of $n$, $t(n)=(-1)^{s(n)}$, and $X(n)=t(v_2((2n)!))$. Two rates follow from elementary binary arithmetic. For $N\ge16$,
$$
\left|\frac1N\sum_{n<N}X(n)\right|\ll
 \sqrt{\frac{\log\log N}{\log N}}.
$$
Uniformly for all integer starting points $B\ge0$,
$$
\left|\frac1N\sum_{n=B}^{B+N-1} X(n)\right|
 \ll \left(\frac{\log\log N}{\log N}\right)^{\delta/(4(1+\delta))},
\quad
\delta=\tfrac12\left(1-\log_2\frac{1+\sqrt{17}}4\right).
$$
The first bound permits a shorter proof because the binary weight of the high prefix is controlled. Both imply equal limiting frequencies of even and odd binary weight for this single exponent. The joint result for several primes uses additional input.

## Autocorrelations of binary digit parity

Write $\gamma(d)$ for the limiting average of $t(u)t(u+d)$ over $0\le u<2^k$ as $k\to\infty$. Truncating at $k$ binary digits changes the product only if adding $d$ crosses a block boundary, a proportion at most $d/2^k$ for $d\le 2^k$. On complete blocks the identical two high signs cancel when the addition stays inside the block. The cyclic average on $\mathbb Z/2^k\mathbb Z$ therefore differs from the limit by at most $2\min(1,d/2^k)$. This also proves existence by the Cauchy criterion. Splitting into even and odd inputs gives
$$
\gamma(0)=1,\qquad \gamma(2j)=\gamma(j),\qquad
\gamma(2j+1)=-\tfrac12[\gamma(j)+\gamma(j+1)].
$$
In particular $\gamma(1)=-1/3$. Sums of $\gamma$ over arbitrary intervals are bounded by an absolute constant because each complete pair $\gamma(2j)+\gamma(2j+1)$ equals $(\gamma(j)-\gamma(j+1))/2$. The same bounded-sum assertion holds for $\gamma(\lceil j/2\rceil)$ by grouping adjacent equal values.

## The prefix bound

First consider an aligned interval $n=U2^m+v$, $0\le v<2^m$, with $s(U)\le 2m+2$. Legendre's identity and the two binary append rules yield
$$
v_2((2n)!)=2n-s(n),\qquad X(n)=t(n)t(n-\lceil s(n)/2\rceil).
$$
Indeed, the low digit of $2n-s(n)$ has the parity of $s(n)$ and its higher digits are those of $n-\lceil s(n)/2\rceil$.

Choose $r=\lceil 2\log_2(m+2)\rceil$, $Q=2^r$, taking $m$ large enough that $r<m/2$. Write $n=AQ+b$. The low word $b$ is uniform in $[0,Q)$ and independent of $S=s(A)$, which has law $s(U)+\mathrm{Binomial}(m-r,1/2)$. Put $c=\lceil(S+s(b))/2\rceil=O(m)$. Outside an event of probability $O(m/Q)$, one has $b\ge c$ and the high factors in $t(n)t(n-c)$ cancel. Thus the mean of $X$ differs by $O(m/Q)$ from the expectation of the cyclic product $t(b)t((b-c)\bmod Q)$.

Take $s_0=\lfloor r/2\rfloor$. For each fixed $b$, replace $S+s(b)$ in this expectation by $S+s_0$. Total variation between the translates of a binomial law by one step equals its largest point mass, which is $O((m-r)^{-1/2})$ by the central binomial bound. A translation by $l$ costs at most $|l|$ times this bound. Averaging over $b$ costs $O(\sqrt{r/m})$ because the standard deviation of $s(b)$ is $\sqrt r/2$. After the replacement, $c'=\lceil(S+s_0)/2\rceil$ is independent of $b$. The cyclic expectation differs from $\mathbb E\gamma(c')$ by $O(m/Q)$. The binomial law is unimodal, and the partial sums of $\gamma(\lceil j/2\rceil)$ are uniformly bounded. Summation by parts gives $|\mathbb E\gamma(c')|\ll (m-r)^{-1/2}$. The resulting aligned-block bound is $O(\sqrt{\log(m+2)/m})$.

Decompose $[0,N)$ into aligned dyadic blocks using the binary expansion of $N$. The blocks shorter than $\sqrt N$ have total length less than $2\sqrt N$. On larger blocks $m\ge(\log_2 N)/2$ and $U<N/2^m\le 2^m$, so the bound for $s(U)$ holds. Averaging yields the first claimed rate.

## All starting points

For the uniform result use an aligned block of size $2^m$ with an arbitrary high prefix $U$. Set $Q=2^K$ where $K<m$. Conditional on $n=u\bmod Q$ inside the block, the residue of $v_2((2n)!)=2n-s(n)$ modulo $Q$ is a fixed constant minus the digit sum of $m-K$ independent fair bits. The absolute value of its $j$th normalized Fourier moment is $|\cos(\pi j/Q)|^{m-K}$. Fourier inversion bounds the total variation from the uniform residue law by $O(Q\exp(-c_0(m-K)/Q^2))$ for some absolute $c_0>0$. This estimate is independent of the high prefix and of $u$.

Write $D_h(n)=v_2((2(n+h))!)-v_2((2n)!)=h+\sum_{j=1}^h v_2(n+j)$. For $1\le h<Q$, except on at most $h/Q$ of the input residues $u$, none of $n+1,\ldots,n+h$ is zero modulo $Q$. On the good residues $D_h$ is fixed by $u$. Conditional on any good residue, replace the low bits of the starting valuation by the uniform law at the cost just estimated. Replacing the product of the full signs by the product of their low signs costs at most twice the probability that adding $D_h$ crosses a $Q$-boundary. Under the uniform law it is at most $\min(1,D_h/Q)$. Comparing the resulting cyclic sign average with $\gamma(D_h)$ incurs the same order of error. The actual residue law contributes its total variation error to each comparison.

Use Haar probability on the 2-adic integers for a random $z$, equivalently the consistent uniform residues modulo all powers of 2. Good-residue proportions and $D_h$ on these residues coincide with the aligned-block calculation. Also $\mathbb E D_h(z)=2h$ by the geometric series for each valuation. Consequently, with $E=O(Q\exp(-c_0(m-K)/Q^2))$, the mean of $X(n)X(n+h)$ over the entire aligned block differs from $\mathbb E_z\gamma(D_h(z))$ by $O(h/Q+E)$. There is no condition on the size of the high prefix.

For each $z$ outside a null set, $h\mapsto D_h(z)$ is strictly increasing. If none of $z+1,\ldots,z+H$ is divisible by $2^H$, summing over powers $2^j$ with $1\le j<H$ gives
$$
D_H(z)\le H+\sum_{j=1}^{H-1}(H/2^j+1)<3H.
$$
The exceptional probability is at most $H/2^H$. Therefore the average of $|\mathbb E\gamma(D_h)|$ over $1\le h\le H$ is bounded by $H^{-1}\sum_{d\le 3H}|\gamma(d)|+H/2^H$.

For completeness let $A_\ell$ be the sum over $0\le j<2^\ell$ of $(\gamma(j)^2+\gamma(j+1)^2)/2$, and $C_\ell$ the analogous sum of $\gamma(j)\gamma(j+1)$. The recurrence gives the exact transfer matrix
$$
\begin{pmatrix}A_{\ell+1}\\ C_{\ell+1}\end{pmatrix}
=\begin{pmatrix}3/2&1/2\\-1&-1\end{pmatrix}
\begin{pmatrix}A_\ell\\ C_\ell\end{pmatrix}.
$$
Its eigenvalues are $(1\pm\sqrt{17})/4$. Thus $A_\ell\ll ((1+\sqrt{17})/4)^\ell$. Enlarge an initial interval to the next dyadic interval and use Cauchy–Schwarz to obtain $\sum_{d\le L}|\gamma(d)|\ll L^{1-\delta}$ with the stated $\delta$.

The finite van der Corput inequality now bounds the square of the sign mean by
$$
O\big(1/H+H/2^m+H^{-\delta}+H/Q+E\big).
$$
The $H/2^m$ term covers the endpoints when converting truncated correlations to full-block averages. Choose $Q$ a power of two within a factor two of $c_1\sqrt{m/\log m}$ for a sufficiently small absolute $c_1>0$, so $E=O(m^{-2})$. Take $H=\lfloor Q^{1/(1+\delta)}\rfloor$. This proves the claimed aligned-block estimate. An arbitrary interval of length $N$ consists of whole aligned blocks of size $2^{\lfloor(\log_2 N)/2\rfloor}$ and at most two partial blocks of total length at most $2\sqrt N$. Averaging proves the uniform result.

The estimates concern the exponent of 2 alone. The attached finite correlations and twelve-prime census are independent numerical checks on the factorial parity questions.
