# Bounds for opposite-parity square Lucas gaps

Viktor Vincze (@vick33), with Codex, 1 December 2026.

Let \(L_n=\alpha^n+\beta^n\), where \(\alpha=(1+\sqrt5)/2\) and \(\beta=-\alpha^{-1}\). For every \(\varepsilon>0\), there are only finitely many triples \(i>j\ge0\), \(m\ge0\) with opposite-parity indices, \(m^2=L_i-L_j\), and \(i-j\ge\varepsilon i\). The Subspace Theorem gives an ineffective cutoff for each \(\varepsilon\). An effective hyperelliptic height bound in the other direction gives \(i-j\gg\log i\).

## The square root along a family with linear gap

Suppose there is an infinite family with \(d=i-j\ge\varepsilon i\). Restrict to a family with fixed index parities and \(i\to\infty\). Write \(u=\lfloor i/2\rfloor\), \(F=\mathbb Q(\alpha)\), and let \(\lambda=1\) for even \(i\) and \(\lambda=\sqrt\alpha\) for odd \(i\). Binet's formula gives
\[
 m=\lambda\alpha^u(1+z)^{1/2},\qquad
 z=-\alpha^{-d}+(-1)^i\alpha^{-2i}-(-1)^j\alpha^{-(i+j)}.
\]
We may take \(0<\varepsilon\le1\). Then \(z=O(\alpha^{-\varepsilon i})\). Choose a fixed Taylor degree \(h\) with \((h+1)\varepsilon>1\) and expand \((1+z)^{1/2}\) to that degree. After multiplying by \(\lambda\alpha^u\) and expanding powers of \(z\), the resulting approximation is
\[
 m=\lambda\sum_{\nu}a_\nu\alpha^{e_\nu}+E,\qquad
 |E|\ll\alpha^{i/2-(h+1)\varepsilon i}.
\]
Initially the coefficients are rational and the exponents have the form
\(e_\nu=u-rd-2si-t(i+j)\) for nonnegative integers \(r,s,t\). The leading exponent \(u\) has coefficient 1. Every other exponent is less than \(u\) by a quantity tending to infinity.

There are only finitely many exponent pairs. Pass to an infinite subfamily on which each pairwise difference is constant or tends to \(+\infty\) or \(-\infty\). Merge each constant-difference class using one of its original exponents as representative, absorbing the fixed power of \(\alpha\) into the coefficient. Discard zero coefficients. The new coefficients lie in \(F\), the leading coefficient is still 1, and the remaining exponents have pairwise differences tending to infinity in absolute value. In particular a nontrivial fixed linear combination of the \(\alpha^{e_\nu}\) is nonzero for all large \(i\). Its largest exponent with a nonzero coefficient dominates the other terms.

## An exact power sum from the Subspace Theorem

Use the vector \(x=(m,(\alpha^{e_\nu})_\nu)\) over the number field \(K=F(\lambda)\), with normalized absolute values. All coordinates except \(m\) are algebraic units, and \(m\) is a positive integer for large \(i\). Thus the nonarchimedean local vector norms equal 1, and the projective height satisfies \(H(x)\le\alpha^{O(i)}\). Each \(e_\nu\) is bounded in absolute value by a fixed multiple of \(i\).

At the real place with \(\alpha>1\) use the form \(X_m-\lambda\sum_\nu a_\nu X_\nu\) in place of \(X_m\), and use coordinate forms for all other coordinates. For even \(i\) this place has weight \(1/2\) in \(F\), and the other real place uses coordinate forms only. For odd \(i\), \(\lambda\) has degree two over \(F\), because a square root of \(\alpha\) in \(F\) would yield a real square root of \(\beta<0\) after conjugation. The two real places of \(K\) lying over \(\alpha>1\) have weight \(1/4\) each. At the second real place, where \(\lambda\) changes sign, use the form \(X_m+\lambda\sum_\nu a_\nu X_\nu\). This has the same absolute value at that place as the first form does at the first place. The complex place uses coordinate forms only and has weight \(1/2\).

At every place the forms are linearly independent. At all archimedean places together their absolute values have product \((m|E|)^{1/2}\), since each unit coordinate has product 1 across those places. This product is exponentially small in \(i\) by \(m\sim\alpha^{i/2}\) and the Taylor error estimate. In particular it is at most \(H(x)^{-\delta}\) for some fixed \(\delta>0\). The normalized Subspace Theorem therefore places these \(x\) in finitely many proper linear subspaces over \(K\). Our use has \(S\) equal to the archimedean places, so that multiplying the local vector norms recovers \(H(x)\). [Schmidt's Subspace Theorem in the required normalization, Theorem 2.1 of Nair, Kumar and Rout](https://arxiv.org/abs/2506.02898)

One subspace contains infinitely many of the vectors and supplies a relation with fixed coefficients. The coefficient of \(m\) is nonzero by the exponent dominance just established. Consequently, on this subfamily,
\[
 m=\sum_{\nu}b_\nu\alpha^{e_\nu},\qquad b_\nu\in F.
\]
For \(K=F\) this is immediate. For \(K\ne F\), average the coefficients with their conjugates under the automorphism of \(K/F\), since all the coordinates of \(x\) are fixed by that automorphism.

## Odd upper index

Divide the exact equality by \(\alpha^u\) and let \(i\) tend to infinity. Every term except the one at \(u\) tends to zero, so its coefficient is \(\lambda=\sqrt\alpha\). This contradicts \(b_\nu\in F\) as proved above.

## Even upper index

Here \(u=i/2\), and the coefficient at the leading exponent \(u\) equals 1 by the same limit. The elementary even-index estimates for A221471 give \(2i<3j+6\) for all sufficiently large even upper indices in an opposite-parity solution. In the formalized estimates, if \(i=2k\), \(k\ge6\), and \(3j+6\le4k\), then the case \(j\le k\) forces \(j=0\). When \(j>k\), the estimate for \(j=k+q\) and \(3q+6\le k\) forces a contradiction. Both cases exclude an odd \(j\). Thus \(3d<i+6\), and \(j\ge 2i/3-O(1)\). [Lean statements and proofs of the even-index estimates](https://github.com/vick33/open-math-agents/blob/4ece55464f907edb1afc4407aeb4d77fcb959c2e/reductions/oeis-a221471.R2.lean)

Apply the conjugation of \(F/\mathbb Q\) to the exact equality. Its term at exponent \(e_\nu\) becomes \(\overline{b_\nu}(-1)^{e_\nu}\alpha^{-e_\nu}\). Comparing the two equalities gives a vanishing sum with exponents among \(e_\nu\) and \(-e_\nu\). Fix the parities of these finitely many exponents by passing to a subfamily. Pass to a further infinite subfamily where differences between the signed exponents are constant or diverge with fixed sign. Again, after merging constant-difference classes, a nonzero coefficient would lead to a dominant term in a sum that vanishes identically. Hence every resulting class coefficient vanishes. The class containing \(u\) has a contribution of 1 from the original leading term and no other original term. It must contain at least one exponent \(-e_\nu\) from a nonzero conjugate term. It follows that \(e_\nu+u\) is constant on this subfamily.

For a representative \(e_\nu=u-rd-2si-t(i+j)\), this constant is \(i-rd-2si-t(i+j)\). Since \(j\ge2i/3-O(1)\), having \(s\) or \(t\) positive would make the expression tend to \(-\infty\). Thus \(s=t=0\) and \(i=rd+c\) for fixed integers \(r,c\). The inequality \(3d<i+6\) and \(d\to\infty\) imply \(r\ge3\), and \(j=(r-1)d+c\).

The gap \(d\) is odd. Put \(X=\alpha^{(d-1)/2}\) and \(T=\alpha X^2=\alpha^d\). Each \(e_\nu\) is now an integer affine function of \((d-1)/2\), so the exact expression for \(m\) is a Laurent polynomial \(R(X)\in F[X,X^{-1}]\) on these values of \(X\). The square equation, with \(i\) even and \(j\) odd, becomes
\[
 R(X)^2=\alpha^c(T^r-T^{r-1})+\alpha^{-c}(T^{-r}+T^{-(r-1)}),\qquad T=\alpha X^2.
\]
The values \(X\) are unbounded, so this is a Laurent polynomial identity.

Let \(B=\alpha^{2c}>0\) and \(P(T)=BT^{2r-1}(T-1)+T+1\), obtained from the right side by multiplication by \(\alpha^cT^r\). A direct calculation gives
\[
 T(T-1)P'(T)-(2rT-(2r-1))P(T)
   =-\bigl((2r-1)T^2+2T-(2r-1)\bigr).
\]
The quadratic on the right has distinct roots. Every multiple root of \(P\) is one of those two roots. A root of multiplicity at least three would be a repeated root of the quadratic by the displayed identity, so each multiple root of \(P\) has multiplicity two. As \(\deg P=2r\ge6\), \(P\) has a simple root. It is nonzero since \(P(0)=1\). Substituting \(T=\alpha X^2\) gives a nonzero simple root of \(P(\alpha X^2)\), since the derivative of the substitution is nonzero at every nonzero \(X\). Hence the Laurent expression for \(m^2\) has a simple root and cannot be a square.

The contradictions in the two parity cases prove finiteness for every \(\varepsilon>0\).


## An effective lower bound on the gap

The other direction follows from an effective hyperelliptic height bound. Put \(Y=F_i-F_j\), where \(F_n=(\alpha^n-\beta^n)/\sqrt5\). For odd \(d=i-j\),
\[
 (L_i-L_j)^2-5Y^2
 =4(\alpha\beta)^j(\alpha^d-1)(\beta^d-1)
 =-4(-1)^jL_d .
\]
Thus every square difference gives the integral point
\[
 5Y^2=m^4+4(-1)^jL_d .
\]
The polynomial \(f(X)=X^4+4(-1)^jL_d\) has four simple roots because its constant term is nonzero and the only root of its derivative is 0. Its degree is four, and with \(b=5\) the joint logarithmic coefficient height is \(\widehat h=\log\max(5,4L_d)\). Apply the hyperelliptic bound with \(K=\mathbb Q\) and \(S=\{\infty\}\), so the field discriminant and the product over finite places equal 1. We obtain
\[
 \log\max(1,m)
 \le16^{54272}\bigl(\max(5,4L_d)\bigr)^{12800}
 \le16^{54272}(8\alpha^d)^{12800}.
\]
These exponents are \(212\cdot4^4\) and \(50\cdot4^4\) in the cited theorem. [Bérczes, Evertse and Győry, *Effective results for hyper- and superelliptic equations over number fields*, Theorem 2.2](https://arxiv.org/abs/1301.7168)

For \(i\ge4\), the largest \(L_j\) with \(j<i\) is \(L_{i-1}\), giving \(m^2\ge L_{i-2}\ge\alpha^{i-2}/2\). Consequently every such solution satisfies
\[
 i\le 2+\frac{\log2+2\cdot16^{54272}8^{12800}\alpha^{12800d}}{\log\alpha}.
\]
In particular, \(d\ge(\log i)/(12800\log\alpha)-O(1)\) with an effective absolute constant. Combining this with the sublinear bound above, every infinite family of opposite-parity solutions with \(i\to\infty\) must have \(\log i\ll d=o(i)\).


## Conditional finiteness under \(abc\)

Assume the rational \(abc\) conjecture. For \(i\ge4\), the three positive numbers \(m^4\), \(5Y^2\), and \(4L_d\) form a sum relation after ordering them. Divide all three by \(g=\gcd(m^4,5Y^2)\). The norm identity implies \(g\mid4L_d\), and the resulting positive integers are pairwise coprime. Their largest term is \(\gg\alpha^{2i-d}\), since \(m^4\gg\alpha^{2i}\) and \(g\ll\alpha^d\).

The radical of their product is at most \(20m|Y|L_d\ll\alpha^{3i/2+d}\). Here \(m\ll\alpha^{i/2}\) and \(|Y|\ll\alpha^i\) follow from Binet's formulas. For every fixed \(\eta>0\), \(abc\) therefore implies
\[
 2i-d \le (1+\eta)(3i/2+d)+O_\eta(1).
\]
Along any infinite family, letting first \(i\to\infty\) and then \(\eta\downarrow0\) gives \(\liminf d/i\ge1/4\). This contradicts the unconditional sublinear-gap result. Thus \(abc\) implies finiteness of all opposite-parity square Lucas differences.

