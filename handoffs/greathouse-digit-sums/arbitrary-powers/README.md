# Arbitrarily many prime digital power sums

Fix a base \(b\ge3\) and any integer \(r\ge1\). There are infinitely many primes \(p\) for which **all** the numbers \(S_k(p)=\sum_{d\text{ digit of }p} d^k\), \(1\le k\le r\), are prime. The primes may be required to have each digit \(1,\ldots,b-1\) occurring \(\frac1b\log_b p+O_{b,r}(\sqrt{\log p})\) times. In particular this gives examples with strictly increasing powered digit sums and with no bound on the number of powers prescribed.

Write \(N_r(X)\) for the corresponding prime count without the digit-count box restriction. Let \(m=b-1,\ B=b-1\), and define linear forms on the count vector \(v\in\mathbb Z^m\) by \(L_i(v)=\sum_{j=1}^m j^i v_j\). Define
\[
 \beta_\ell=(1-1/\ell)^{-r}\,
 \Pr_{v\in\mathbf F_\ell^m}\big(L_1(v)\cdots L_r(v)\ne0\big),
 \qquad K=\frac B{\varphi(B)}\prod_{\ell\ {\rm prime}}\beta_\ell .
\]
Then \(0<K<\infty\), \(N_r(X)\ll\pi(X)/(\log\log X)^r\) on every large cutoff, and
\[
   N_r(X)\sim K\,\frac{\pi(X)}{(\log\log X)^r}
\]
on a set of logarithmic density one. For each fixed tolerance \(\epsilon>0\) the exceptional set in \(Y=\log_b X\in[H,2H]\) has measure \(O_{A,b,r,\epsilon}(H/(\log H)^A)\) for every fixed \(A>0\). Thus the all-cutoff lower bound \(N_r(X)\ge X\exp(-O_{A,b,r}(\log X/(\log\log X)^A))\) and the normalized logarithmic mean in the preceding manuscript also hold without restricting \(r\).

The extension to \(r>m\) uses the almost-all short-interval Gowers theorem. The published small-box Hardy–Littlewood theorem for *all* boxes in Part I assumes a longer side. We give the replacement of its one analytic input below. This is a deduction from the two papers, rather than a direct invocation of their all-box theorem. [Matomäki, Shao, Tao and Teräväinen, Higher uniformity of arithmetic functions in short intervals I, Theorem 1.7 and §10](https://doi.org/10.1017/fmp.2023.28), [Matomäki, Radziwiłł, Shao, Tao and Teräväinen, Part II, Theorem 1.3(i) and Lemma 8.4](https://doi.org/10.1007/s00222-026-01408-6).

## The local product

The forms are pairwise nonproportional over \(\mathbb Q\): for exponents \(i\ne j\), columns 1 and 2 have determinant \(2^j-2^i\ne0\). Thus for all but the finitely many primes dividing the nonzero product of these determinants each pair remains independent. Each single bad event \(L_i=0\) has probability \(1/\ell\) and each pair of bad events has probability \(1/\ell^2\) at these primes. Bonferroni's inequalities give \(\beta_\ell=1+O_r(\ell^{-2})\). Every local probability is strictly positive because the vector \((1,0,\ldots,0)\) maps to \((1,\ldots,1)\). These facts give absolute convergence to a positive constant.

If \(r\le m\), the previous Vandermonde calculation evaluates this product explicitly. For arbitrary \(r\) in ternary, set \(u_2=1\) and \(u_\ell=\min(r,\operatorname{ord}_\ell 2)\) for odd primes. There are exactly \(u_\ell\) distinct slopes in \(L_k(v)=v_1+2^k v_2\). The forbidden lines meet only at the origin. Hence
\[
 \Pr(L_1\cdots L_r\ne0)=
 \frac{(\ell-1)(\ell+1-u_\ell)}{\ell^2}.
\]
This formula, including \(\ell=2\), is verified in Lean for any nonempty finite set of field slopes.

## A uniform upper bound for the Gaussian tails

Apply the Gaussian transfer for the \(m\) digit counts from MMR Theorem 2.3 as in the preceding manuscript. Its absolute total error, after truncation at \(O(\sqrt{Y\log Y})\) from the mean in each coordinate, is \(o(\pi(X)/(\log Y)^r)\). In that range all the \(L_i\asymp Y\); once \(L_1\) is prime, input admissibility \((L_1,B)=1\) holds. The Gaussian transfer contributes the fixed prefactor \(B/\varphi(B)\). [Martin–Mauduit–Rivat, Theorem 2.3](https://www.numdam.org/item/10.24033/bsmf.2781.pdf).

Let the count coordinates range over one translated cube of side \(h\asymp\sqrt H\), with \(Y\in[H,2H]\) and its digits in the truncation range. For squarefree \(d\le h^{1/4}\), the number of vectors with \(d\mid\prod_iL_i(v)\) equals
\[
  h^m g(d)+O_m(h^{m-1}d)
\]
where \(g(\ell)=\Pr_{\mathbf F_\ell^m}(\prod_iL_i=0)\) and \(g\) is multiplicative on squarefree integers. Indeed, each residue vector has \(h^m/d^m+O_m((h/d)^{m-1})\) representatives. We have \(0<g(\ell)<1\) at every prime and \(g(\ell)=r/\ell+O_r(\ell^{-2})\) except at finitely many primes.

For completeness take \(z=h^{1/16}\), \(h_0(d)=\prod_{\ell\mid d}g(\ell)/(1-g(\ell))\) on squarefree \(d\), and \(G=\sum_{d\le z}\mu^2(d)h_0(d)\). The Selberg square gives at most \(h^m/G+O(h^{m-1}z^6)\) survivors of sieving primes \(\ell\le z\). To see the coefficient bound directly, diagonalize \(\sum\lambda_a\lambda_b g([a,b])\) by writing \(y_j=\sum_{j\mid a}\lambda_a g(a)\). The identity \(1/g((a,b))=\sum_{j\mid(a,b)}1/h_0(j)\) gives the diagonal form \(\sum_jy_j^2/h_0(j)\); choose \(y_j=\mu(j)h_0(j)/G\) on the squarefree support \(j\le z\). Inversion gives \(\lambda_1=1,\ |\lambda_a|\le1/g(a)\le a\), since each prime event contains the hyperplane \(L_1=0\). The quadratic remainder is bounded by \(O(h^{m-1}z^2(\sum|\lambda_d|)^2)\). The main form is \(1/G\). Finally \(G\gg(\log z)^r\): on divisors of \(\prod_{\ell\le z^\alpha}\ell\) weighted by \(h_0\), the total mass is \(\prod(1-g(\ell))^{-1}\asymp(\log z)^r\) by Mertens' theorem, and the weighted mean of \(\log d\) is \(\sum_{\ell\le z^\alpha}g(\ell)\log\ell\le 2r\alpha\log z+O(1)\). Fix \(\alpha<1/(8r)\); Markov's inequality retains at least half the mass below \(z\). This proves the claimed \(O(h^m/(\log H)^r)\) bound independently of the cube's position. All prime output values in the central region exceed \(z\). Covering the truncated Gaussian by these cubes now gives a summable Gaussian tail *after* normalization by \((\log H)^r\), as well as the all-\(X\) upper bound.

## The local prime-pattern asymptotic on moving boxes

Fix a box \(K_Y=(Y/b)\mathbf1+\sqrt H\,K\) of digit counts, where \(K\) is a fixed compact axis-aligned box of nonzero volume. We claim that, except on the indicated set of \(Y\),
\[
 \frac{1}{H^{m/2}}\sum_{v\in K_Y\cap\mathbb Z^m}
              \prod_{i=1}^{r}\Lambda(L_i(v))
 \ \longrightarrow\ \operatorname{vol}(K)\prod_\ell\beta_\ell .
 \tag{1}
\]
Here and below the convergence on a dyadic block means that the exceptional-measure estimate holds at every fixed tolerance.

We detail the localization because \(L_i(v)\) have different leading means and the published uniform-length range in Part I cannot be directly substituted. Fix \(w\) large, write \(W=\prod_{\ell\le w}\ell\), and split the count vector into its \(W^m\) residue classes \(v\bmod W\). On a class for which each \(L_i\) is a unit mod \(W\), write \(v=Wn+a\), then translate \(n\) to center its box at the origin. The old forms become \(W\dot L_i(n)+M_i\), with \(M_i\) coprime to \(W\). Recenter the arguments of the one-dimensional functions separately so that the residual forms take values in \([1,N]\), where \(N\asymp_{K,b,r}\sqrt H/W\). Their coefficients stay fixed and their constant terms are \(O_{K,b,r}(N)\). This can be done by using the lower corner of the box and positivity of all coefficients. Choose \(N\) constant throughout the dyadic block after \(W\) is fixed. Each required interval for the \(W\)-tricked function starts at
\[
    \frac{\mu_iY+s_i\sqrt H}{W}+O_{b,r}(1),\qquad
    \mu_i=b^{-1}\sum_{d=1}^m d^i>0,
\]
with \(s_i\) a fixed linear expression in the corner coordinates. The \(O(1)\) accounts for integer translations and choosing the particular residue \(a\).

* Part II Theorem 1.3(i) gives the \(U^{s+1}[N]\)-norm of \((\varphi(W)/W)\Lambda(W\cdot+a_i)-1\) as \(o_{w\to\infty}(1)\) for almost every such start, uniformly in reduced \(a_i\bmod W\). Use any finite complexity \(s\) of the pairwise nonproportional system. At argument size \(\asymp H/W\), the interval length \(\asymp\sqrt H/W\) lies strictly inside the theorem's \(1/3+\epsilon\) to \(1-\epsilon\) range. The affine map above multiplies measures by \(\mu_i/W\). The exceptional set therefore has measure \(O_A(H/(\log H)^A)\) after pulling back to \(Y\). Moving an endpoint by a bounded amount affects the normalized \(2^{s+1}\)-th power of a Gowers correlation by \(O_{s}((\log H)^{2^{s+1}}/N)\): one of the finitely many cube vertices must hit the altered boundary. Thus rounding the starting point to the integer required for each progression is legitimate.
* The remaining arguments are those in Part I, proof of Theorem 1.7, equations (10.8)–(10.9). Its shifted \(W\)-tricked majorants (Lemma 9.6 and the common majorant construction immediately following (10.9)) apply already at lengths at least a fixed positive power of the argument. They allow different shifts \(M_i\) of size \(O_{b,r}(H)\). Relative generalized von Neumann, in the finite-complexity form of Part II Lemma 8.4, then makes each telescoping term with a nonconstant factor \(o_{w\to\infty}(N^m)\). The convex bodies, coefficients, number of forms and ratio of side lengths are uniformly bounded in this use. The single analytic replacement relative to Part I §10 is its all-interval Gowers bound by the almost-all bound above. No uniformity at exceptional starts is needed.
* Restoring constants and summing admissible classes gives main factor
\[
 \left(\frac W{\varphi(W)}\right)^r
 \frac{\#\{a\bmod W:\gcd(\prod_iL_i(a),W)=1\}}{W^m}
 =\prod_{\ell\le w}\beta_\ell .
\]
The same bounded product multiplies the normalized \(o_w(1)\) error, as in Part I (10.9). One may take \(w=w(H)\) tending to infinity sufficiently slowly on dyadic blocks, with \(W\le\log\log H\), to meet all large-argument thresholds in the double limit. Taking unions over \(O_{K,b,r}(W^m)\) classes, the finitely many forms and cube corners costs at most a fixed power of \(\log\log H\), absorbed by beginning with a larger \(A\). Equivalently, for a given accuracy fix a sufficiently large \(w\) and then make \(H\) large. The proof of the generalized von Neumann bound has errors tending to zero with the prescribed uniformity and pseudorandomness tolerances.
* Prime powers other than primes are negligible, including on the discarded nonunit classes. Every \(L_i\) ranges over \(O_{K,b,r}(\sqrt H)\) values near a fixed positive multiple of \(H\). There are \(O_{K,b,r}(\log H)\) proper prime powers there: for each exponent \(k\ge2\) the sequence \(n^k\) has spacing \(\gg \sqrt H\) in this range, and \(k=O(\log H)\). Each value fixes \(v_1\) when the other coordinates have been chosen, giving \(O(H^{(m-1)/2}(\log H)^{r+1})\) total weighted contribution. Every remaining prime has \(\log L_i(v)=\log H+O_{K,b,r}(1)\).

This proves (1) with arbitrary fixed final accuracy. Apply it on a finite mesh to the normalized digit Gaussian, use the uniform cube bound to remove the tails, and use that its integral is one in the original count coordinates. This proves the typical asymptotic. Restricting to any one fixed central cube of positive volume proves the stated infinitude with every digit count within \(O(\sqrt{\log p})\) of its mean: discard inputs \(p< X/(\log X)^{r+2}\), whose number is negligible on the good cutoffs. The quantitative all-cutoff lower bound follows from monotonicity exactly as in the preceding manuscript.

## Reciprocal sums at all cutoffs

When \(r\ge2\), partial summation gives the ordinary-limit equivalence
\[
  \sum_{\substack{p>X\\ S_1(p),\ldots,S_r(p)\ {\rm prime}}}\frac1p
  \sim\frac{K}{(r-1)(\log\log X)^{r-1}} .
\]
Indeed, \(N_r(X)/X\) is negligible at that scale. By the PNT the remaining integral \(\int_X^\infty N_r(t)\,dt/t^2\) is the integral of the normalized count against \(du/[u(\log u)^r]\) with \(u=\log t\), up to a uniform \(1+o(1)\) factor. On each dyadic \(u\)-block the normalized count is bounded and differs from \(K\) by less than any fixed \(\epsilon\) outside a proportion \(O_A((\log u)^{-A})\). Summing those weighted errors gives a relative \(O(\epsilon)+o(1)\), and then \(\epsilon\downarrow0\). For \(r=1\) the same reasoning on initial intervals gives \(K\log\log\log X\) as the asymptotic for the divergent reciprocal sum.

The same partial summation applied to the previous paper's cubic pair gives
\[
 \sum_{\substack{p>X\\ S_1(p),S_3(p)\ {\rm prime}}}\frac1p
 \sim \frac{9}{2\log\log X}.
\]
For [OEIS A176179](https://oeis.org/A176179/internal), corresponding to the first three decimal powers, the reciprocal tail is \(9/(2(\log\log X)^2)\) asymptotically. Harman's result for a single ordinary sum is an earlier antecedent. [Harman, Counting primes whose sum of digits is prime](https://cs.uwaterloo.ca/journals/JIS/VOL15/Harman/harman2.pdf).

The supplementary Lean source checks the rational determinant establishing finite complexity and the exact two-dimensional local count for every finite set of slopes. The proof of the prime-pattern asymptotic uses the cited analytic results.

## Every power, and finite checks

For any list of digits, every positive digital power sum is prime exactly when all digits are 0 or 1 and the number of ones is prime. Indeed, \(q=S_1\) must itself be prime and Fermat's theorem gives \(S_q\equiv S_1=0\bmod q\). If some digit is at least 2 then \(S_q>S_1=q\); otherwise every power sum equals the number of ones. The full equivalence for arbitrary lists is Lean-checked here. The coordinator independently formalized the first-sum Fermat obstruction.

Two different sieves on Gaston and Beauty recorded all 4,118,054,813 primes through \(10^{11}\) by digit multiset, yielding identical tables with 109,002 profiles and SHA-256 `795263ec1649520856bba5658a6b8777b748665992d90b95bdab5d1f3be98173`. Excluding 0/1-digit inputs, the counts with the first \(r=1,\ldots,9\) digital power sums prime were respectively 1,418,467,665; 479,552,162; 189,730,356; 54,671,155; 16,772,662; 3,570,601; 1,255,514; 538,376; 71,350. No nontrivial run of length 10 occurred. The least prime for a run of nine was 1,113,997. Another 85 primes in the interval had only digits 0 and 1 and prime Hamming weight. The coordinator supplied these counts. They illustrate the asymptotic existence result without providing its proof.

The included ternary-product program verifies the finite-field formula by independently enumerating all residue pairs in 340 cases. It then uses directed rational rounding to enclose ten Euler products. For \(P=10^6,\ 2\le r\le20\) and \(\ell>P\), equality \(2^i\equiv2^j\pmod\ell\) for \(1\le i<j\le r\) is impossible because \(0<2^{j-i}-1<P\). Hence \(u_\ell=r\) in the tail. With \(a=r-1\) we get
\[
  0\le-\log\beta_\ell
   =\sum_{j\ge2}\frac{a^j-a}{j\ell^j}
   \le \frac{a^2}{2\ell^2(1-a/\ell)}
   \le \frac{a^2}{\ell^2}.
\]
It follows from \(\sum_{n>P}n^{-2}\le1/P\) that the multiplicative tail lies in \([1-a^2/P,1]\). For instance \(42946.458198\le K_{3,10}\le42949.937144\), and \(178713710779.213040\le K_{3,20}\le178778249727.364619\).

