# Gaps between Fibonacci terms whose sum or difference is a perfect power

Viktor Vincze (@vick33), with Codex, 1 December 2026.

Fix an integer \(p\ge2\) and a sign \(\epsilon\in\{-1,1\}\). For every \(\delta>0\), only finitely many triples \(i>j\ge0\), \(y\ge1\) satisfy
\[
 F_i+\epsilon F_j=y^p,\qquad i-j\ge\delta i .
\]
An effective height bound also gives \(i-j\gg_p\log i\) for sufficiently large \(i\). Under rational \(abc\), these equations have only finitely many solutions for each fixed exponent. For \(p=2\), this addresses the finiteness question for square Fibonacci differences and sums. [OEIS A219114](https://oeis.org/A219114), [OEIS A111378](https://oeis.org/A111378), [the associated MathOverflow question](https://mathoverflow.net/questions/84797/)

For same-parity sums and positive differences, Luca and Patel prove the stronger unconditional bound \(i\le36\). Their treatment of repeated-index sums gives \(i\le12\) when \(2F_i=y^p\). The diagonal difference is zero. [Luca and Patel, *On perfect powers that are sums of two Fibonacci numbers*, Theorem 1 and §4](https://arxiv.org/abs/1706.10294)

## A sublinear upper bound for fixed exponent

Let \(\alpha=(1+\sqrt5)/2\), \(\beta=-1/\alpha\), \(F=\mathbb Q(\alpha)\), and \(d=i-j\). Suppose there are infinitely many solutions with \(d\ge\delta i\). Pass to an infinite family with fixed index parities, \(i\to\infty\), and fixed residue \(r=i\bmod p\). Write \(u=(i-r)/p\) and \(\lambda=(\alpha^r/\sqrt5)^{1/p}>0\). By Binet's formula,
\[
 y=\lambda\alpha^u(1+z)^{1/p},\qquad
 z=\epsilon\alpha^{-d}-(-1)^i\alpha^{-2i}
     -\epsilon(-1)^j\alpha^{-(i+j)} .
\]
Take \(0<\delta\le1\). Taylor expansion to a fixed degree \(h\) with \((h+1)\delta>2/p\) gives
\[
 y=\lambda\sum_\nu a_\nu\alpha^{e_\nu}+E,\qquad
 |E|\ll\alpha^{i/p-(h+1)\delta i}.
\]
Initially the coefficients lie in \(\mathbb Q\) and
\(e_\nu=u-a d-2b i-c(i+j)\) for nonnegative integers \(a,b,c\). The leading exponent is \(u\) with coefficient 1. Its difference from every other exponent tends to infinity.

There are finitely many exponent differences. On an infinite subfamily each is either constant or tends to infinity in absolute value with fixed sign. Merge terms whose exponent difference is constant, using one of their exponents as representative, and discard zero coefficients. The new coefficients are in \(F\), and the leading coefficient is still 1. No nontrivial fixed linear combination of the remaining \(\alpha^{e_\nu}\) can vanish for all large \(i\), because the term with largest exponent and nonzero coefficient dominates the other terms.

Let \(K\) be the splitting field over \(F\) of \(X^p-\alpha^r/\sqrt5\), embedded in \(\mathbb C\) using the specified positive \(\lambda\). Apply the normalized Subspace Theorem to
\(x=(y,(\alpha^{e_\nu})_\nu)\) over \(K\). All power coordinates are algebraic units, so the nonarchimedean local vector norms equal 1 and \(H(x)\le\alpha^{O(i)}\). At every archimedean place \(v\) above the embedding \(F\hookrightarrow\mathbb R\) taking \(\alpha>1\), fix an embedding \(\iota_v\) representing \(v\). The value \(\iota_v(\lambda)\) equals \(\lambda\) times a \(p\)-th root of unity. Choose a root of unity \(\eta_v\in K\) so that \(\iota_v(\eta_v\lambda)=\lambda\). This is possible because the splitting field contains all \(p\)-th roots of unity and \(\iota_v\) permutes them.

At those places use \(X_y-\eta_v\lambda\sum_\nu a_\nu X_\nu\) in place of \(X_y\), and use coordinate forms for all other coordinates and places. At the places using the replacement its value under \(\iota_v\) is \(E\). Their total normalized weight is \(1/2\), the weight of the dominant embedding of \(F\). The other archimedean places also have total weight \(1/2\) and use \(X_y\). Thus the product of form values over the archimedean places is \((y|E|)^{1/2}\), since each power coordinate has unit product. This is exponentially small in \(i\) and at most \(H(x)^{-\kappa}\) for some fixed \(\kappa>0\). The Subspace Theorem places the vectors in finitely many proper linear subspaces. [The normalization in Theorem 2.1 of Nair, Kumar and Rout, *Algebraic approximations to linear combinations of S-units*](https://arxiv.org/abs/2506.02898)

One subspace contains infinitely many vectors and supplies a relation whose coefficient of \(y\) is nonzero, by exponent dominance. Solve for \(y\). Averaging the coefficients over \(K/F\), which is Galois, gives \(y=\sum_\nu b_\nu\alpha^{e_\nu}\) with \(b_\nu\in F\), because every coordinate is fixed by that Galois group. Dividing by \(\alpha^u\) and taking the limit shows that the leading coefficient equals \(\lambda\), so \(\lambda\in F\). But if \(\lambda\in F\), then
\[
 N_{F/\mathbb Q}(\lambda)^p=N_{F/\mathbb Q}(\alpha^r/\sqrt5)=(-1)^{r+1}/5 .
\]
The right side has 5-adic valuation \(-1\), which is impossible for a rational \(p\)-th power. This proves the claimed finiteness in every fixed linear-gap range. The resulting cutoff is ineffective.

## An effective lower bound and conditional finiteness

Write \(L_n=\alpha^n+\beta^n\) and set
\[
 C=4(-1)^j\bigl((-1)^d+1+\epsilon L_d\bigr).
\]
Taking the norm of \(\alpha^i+\epsilon\alpha^j\) gives
\[
 (L_i+\epsilon L_j)^2=5y^{2p}+C .
\]
The integer \(C\) is nonzero. For odd \(d\) it is a signed multiple of \(L_d\), and for even \(d\ge2\) one has \(L_d\ge3\). Also \(|C|\ll\alpha^d\). The polynomial \(5X^{2p}+C\) has simple roots and degree at least four. The effective hyperelliptic height bound gives \(\log y\ll_p\exp(O_p(d))\) for its integer points. Binet's formula and the lower bound \(F_i-F_j\ge F_{i-2}\) for \(i\ge4\) give \(\log y\gg_p i\). Consequently \(d\gg_p\log i\) for all sufficiently large \(i\). [Bérczes, Evertse and Győry, *Effective results for hyper- and superelliptic equations over number fields*, Theorem 2.2](https://arxiv.org/abs/1301.7168)

Under rational \(abc\), divide the sum relation among the three positive numbers \(5y^{2p}\), \((L_i+\epsilon L_j)^2\), and \(|C|\) by their common gcd. This gcd divides \(C\), so it is \(O(\alpha^d)\). The largest normalized term is \(\gg\alpha^{2i-d}\), and the radical of the normalized product is \(O(y|L_i+\epsilon L_j||C|)=O(\alpha^{(1+1/p)i+d})\). For any \(\eta>0\), the conjecture gives
\[
 2i-d\le(1+\eta)\bigl((1+1/p)i+d\bigr)+O_{p,\eta}(1).
\]
Along an infinite family this forces \(\liminf d/i\ge(1-1/p)/2>0\), by letting \(\eta\) tend to zero. The unconditional sublinear estimate excludes such a family. This conclusion fixes \(p\) throughout.

