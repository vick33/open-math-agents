# Critical and supercritical gcd moments

Choose an ordered pair of positive powerful integers \((a,b)\) uniformly among those with \(a+b\le X\), and put \(G_X=\gcd(a,b)\). Let \(A=\zeta(3/2)/\zeta(3)\), \(C=\pi A^2/4\), and let \(\delta_1>0\) be the limiting coprime fraction. The sample size is asymptotic to \(CX\). The single-coordinate limiting probability of divisibility by \(p\) is
\[
t_p(1)=\frac{1}{p-\sqrt p+1}.
\]
[Mean estimate](MEAN.md) · [Local gcd law](GCD-DISTRIBUTION.md)

For \(w=p^{-1/2}\), put
\[
\lambda_p=\frac{1+w}{1-w+2w^2},\qquad
H(z)=\prod_p\left[1+(\lambda_p-1)p^{-2z}+\lambda_p p^{-3z}\right].
\]
The critical moment has the asymptotic
\[
\mathbb E[G_X^{1/2}]\sim\frac{\delta_1 H(1/2)}{2}\log X.
\]
At every fixed \(s>1/2\),
\[
\mathbb E[G_X^s]\sim K_s X^{s-1/2},\qquad
K_s=\frac{4}{\pi A(2s+1)}
\sum_{\substack{m,n\ge 1\\ \gcd(m,n)=1}}
\frac{\displaystyle\prod_{p:\,v_p(m)=1\ \text{or}\ v_p(n)=1}t_p(1)}
{(m+n)^{s+1/2}}.
\]
The series defining \(K_s\) is positive and converges.

## Weighted powerful integers

For all positive integers \(j\), let \(W(j)=\prod_{p\mid j}(1+p^{-1/2})^2\). The identity \(W(j)=\sum_{d\mid j}h(d)\) uses the squarefree multiplicative function with \(h(p)=2p^{-1/2}+p^{-1}\). Since \(\sum_d h(d)/d\) converges, \(\sum_{j\le u}W(j)\ll u\). Also \(\sum_{j\ge1}W(j)j^{-3/2}<\infty\), by partial summation.

Write each powerful \(g\) uniquely as \(a^2b^3\) with \(b\) squarefree. The bound \(W(g)\le W(a)W(b)\), followed by the two preceding estimates, gives
\[
\sum_{\substack{g\le T\\g\ {\rm powerful}}}W(g)\ll \sqrt T.
\]
Imposing \(p\mid g\) forces \(p\mid a\) or \(p\mid b\). In the first sum use \(\sum_{a\le u,p\mid a}W(a)\le W(p)\sum_{j\le u/p}W(j)\ll u/p\). In the second use \(\sum_{p\mid b}W(b)b^{-3/2}\le W(p)p^{-3/2}\sum_jW(j)j^{-3/2}\). Thus uniformly in \(p,T\),
\[
\sum_{\substack{g\le T\\g\ {\rm powerful},\,p\mid g}}W(g)\ll \frac{\sqrt T}{p}.
\]

The gcd of two powerful integers is powerful, since its prime valuations are minima. For each \(g\) powerful, the number of powerful multiples of \(g\) at most \(X\) is \(O(\sqrt{X/g}\,W(g)^{1/2})\). Indeed, after dividing by \(g\), exponent \(1\) can occur only at primes dividing \(g\). Factoring out the product of those primes leaves a powerful number. Sum the powerful counting bound over all such squarefree products. Squaring this bound and summing over powerful \(g\ge T\), followed by dyadic summation, gives the uniform tail \(\Pr(G_X\ge T)\ll T^{-1/2}\) for \(X\) large. It follows that for each fixed \(0\le s<1/2\), the \(s\)-th moment converges to the corresponding moment of the limiting gcd distribution, by truncation at \(T\) and a uniform bound \(O_s(T^{s-1/2})\) for the discarded part.

## The critical constant

For finite sets of primes \(D\), let \(N_D(Y)\) count ordered coprime positive \(m,n\) with \(m+n\le Y\) and with all primes of exponent \(1\) in their factorizations lying in \(D\). Put \(D(g)=\{p:p\mid g\}\). The number of pairs of gcd exactly \(g\) is \(N_{D(g)}(X/g)\) for powerful \(g\). This follows by writing \(a=gm\) and \(b=gn\).

For \(e\ge2\), the limiting probability for a given local gcd valuation \(e\) is \(p^{-e}(1-p^{-1})/(1-w+w^2)^2\). Dividing by the local probability of valuation zero shows that the limiting mass at a powerful \(g\) is
\[
\delta_g=\frac{\delta_1}{g}\prod_{p\mid g}\lambda_p .
\]
Taking \(g=\prod_{p\in D}p^2\) now gives \(N_D(Y)\sim C\delta_1Y\prod_{p\in D}\lambda_p\) for each fixed \(D\).

Fix a prime cutoff \(P\) and write \(D_P(g)=\{p\mid g:p\le P\}\). Any ordered pair counted by \(N_{D(g)}(Y)-N_{D_P(g)}(Y)\) has at least one exponent \(1\) at a prime \(p\mid g\) with \(p>P\). The single-coordinate count with that exponent fixed at \(1\) is
\[
O\!\left(\sqrt{Y/p}\prod_{\substack{q\mid g\\q\ne p}}(1+q^{-1/2})\right).
\]
To see this, remove the exact product of exponent-\(1\) primes and bound the remaining powerful numbers. Bounding the other coordinate by its unrestricted count under \(D(g)\), and applying a union bound, gives
\[
0\le N_{D(g)}(Y)-N_{D_P(g)}(Y)
\ll Y\,W(g)\sum_{\substack{p\mid g\\p>P}}p^{-1/2}.
\]
Apply the weighted bound with \(p\mid g\) and partial summation to get
\[
\sum_{\substack{g\le X/2\\g\ {\rm powerful},\,p\mid g}}\frac{W(g)}{\sqrt g}
\ll \frac{1+\log X}{p}.
\]
Consequently the error from replacing the allowed set by \(D_P(g)\) in the unnormalized critical moment is \(O(X(1+\log X)\sum_{p>P}p^{-3/2})\). The implied constant is independent of \(P\).

Let \(L_P(g)=\prod_{p\mid g,p\le P}\lambda_p\) on powerful \(g\). Put \(\lambda_{p,P}=\lambda_p\) for \(p\le P\) and \(1\) for the other primes, and define \(H_P\) by using these local weights in the product for \(H\). The Dirichlet series of \(L_P\) is \(\zeta(2z)H_P(z)\). This follows from multiplying the local powerful factor \(1+\lambda_{p,P}p^{-2z}/(1-p^{-z})\) by \(1-p^{-2z}\). Here \(\lambda_p-1=2w(1-w)/(1-w+2w^2)\ge0\), so the coefficients of \(H_P\) are nonnegative. They are summable at \(z=1/2\), because \(\lambda_p-1=O(p^{-1/2})\). Convolving with the indicator of squares and using dominated convergence gives
\[
\sum_{\substack{g\le T\\g\ {\rm powerful}}}L_P(g)\sim H_P(1/2)\sqrt T .
\]
Partial summation then gives \(\sum_{g\le T,\ g\ {\rm powerful}}L_P(g)/\sqrt g\sim (H_P(1/2)/2)\log T\).

There are finitely many sets \(D_P(g)\). For fixed \(P\), the asymptotic for \(N_{D_P(g)}(Y)\) has an arbitrarily small relative error uniformly over these sets once \(Y\ge Y_0\). Use it when \(g\le X/Y_0\). The remaining \(X/Y_0<g\le X/2\) contribute \(O(X(1+\log Y_0))\) to the unnormalized critical moment, by the weighted powerful count and \(N_{D_P(g)}(X/g)\ll (X/g)W(g)\). Thus the fixed-\(P\) critical sum, divided by \(CX\log X\), tends to \(\delta_1 H_P(1/2)/2\). Let \(P\) tend to infinity. Absolute convergence gives \(H_P(1/2)\to H(1/2)\), and the previous uniform error tends to zero after the same normalization.

## Supercritical constants

For each coprime ordered pair \(m,n\ge1\), let \(R(m,n)\) be the product of the primes with exponent \(1\) in either coordinate. Scaling by a powerful \(g\) yields two powerful numbers precisely when \(R(m,n)\mid g\). Reversing the finite sums expresses the unnormalized \(s\)-th moment as
\[
\sum_{\substack{m,n\ge1\\ \gcd(m,n)=1}}\ 
\sum_{\substack{g\le X/(m+n)\\g\ {\rm powerful},\,R(m,n)\mid g}}g^s .
\]
For each fixed squarefree \(R\), the number of powerful \(g\le y\) divisible by \(R\) is asymptotic to \(A\sqrt y\prod_{p\mid R}t_p(1)\), by the single-coordinate local law. By partial summation the corresponding sum of \(g^s\) is asymptotic to \(A y^{s+1/2}\prod_{p\mid R}t_p(1)/(2s+1)\).

Uniformly in \(R,y\), the unweighted count is \(O\big(\sqrt y\prod_{p\mid R}b(p)\big)\) for \(b(p)=p^{-1}+p^{-3/2}\). At each \(p\mid R\), remove \(p^3\) if its valuation in \(g\) is three and remove \(p^2\) otherwise. Every resulting number is powerful, so summing the unrestricted bound over these choices gives the product. Multiplying by \(y^s\) bounds the weighted sum for \(s>1/2\).

An integer \(m\) with exact exponent-\(1\) prime product \(r\) is \(r\) times a powerful integer. Thus the sum of weights \(\prod_{v_p(m)=1}b(p)\) over \(m\le U\) is \(O(\sqrt U)\), by the convergent product \(\prod_p(1+b(p)/\sqrt p)\). For coprime \(m,n\), the weight for \(R(m,n)\) is the product of the two weights. The total weighted pair count with \(m+n\le U\) is therefore \(O(U)\). Since \(s+1/2>1\), dyadic summation gives a summable majorant after division by \(X^{s+1/2}\). Dominated convergence and the sample size \(CX(1+o(1))\) give the stated \(K_s\).
