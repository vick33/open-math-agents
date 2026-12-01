# Uniform densities in translated intervals

The factorial parity theorem strengthens to a uniform density statement. Fix distinct primes \(p_1,\ldots,p_k\), a progression \(a+dn\) and a binary digit-sum parity for each factorial valuation. Then
\[
 \sup_{A\ge0}\left|\frac1X\#\{A\le n<A+X:
        v_{p_i}((a+dn)!)\text{ has the required parity of binary digit sum for every }i\}
       -2^{-k}\right|\longrightarrow0.
\]
Use any nonnegative representative \(a\). In particular all these patterns recur with bounded gaps in the progression. The rest of this note proves the uniform version from elementary digit expansions and finite Fourier analysis. The prime 2 and primes dividing \(d\) are included.

## Uniform modular distribution

First replace the digit parity tests by fixed residue conditions \(e_p(N)=v_p(N!)\equiv t_p\bmod m_p\). We show their joint uniform distribution, independently of any fixed index progression, with convergence uniform in its starting point. Berend and Kolesnik established the initial-interval distribution. A more general translated-interval result, also treating factorial units and supplying power savings, was given by Howe, Huffman, Kohlmeyer and Kruer, Theorem 1.1. We need only the following qualitative special case and give its proof. [Berend–Kolesnik](https://doi.org/10.1016/j.jnt.2006.08.010) · [Howe–Huffman–Kohlmeyer–Kruer](https://hexagonmath.org/2611.00310v1)

Write \(e(u)=\exp(2\pi i u)\). For one prime \(p\) and a fixed nonintegral rational \(\alpha\), set \(B_p(n)=e(\alpha e_p(n))\). Writing \(n=\sum_{j=0}^{K-1}n_jp^j<p^K=Q\), Legendre's identity gives
\[
 e_p(n)=\sum_{j<K} n_j\frac{p^j-1}{p-1}.
\]
Thus the normalized Fourier sum \(Q^{-1}\sum_{n<Q} B_p(n)e(\beta n)\) is a product of the digit factors \(D_p(\theta_j)=p^{-1}\sum_{t=0}^{p-1}e(t\theta_j)\), with
\[
 \theta_j=\alpha(p^j-1)/(p-1)+\beta p^j,\qquad
 \theta_{j+1}=p\theta_j+\alpha .
\]
The continuous function \(|D_p(u)D_p(pu+\alpha)|\) has maximum strictly below one on the circle. Equality would require both \(u\) and \(pu+\alpha\) to be integral, since equality in the triangle inequality for \(D_p\) forces all its unit summands to agree. Pairing adjacent factors therefore gives
\[
 \sup_\beta\left|Q^{-1}\sum_{n<Q}B_p(n)e(\beta n)\right|\ll Q^{-\epsilon}
\]
for a fixed \(\epsilon=\epsilon(p,\alpha)>0\). Decrease it, if necessary, so \(0<\epsilon<1/2\).

Let \(b=v_p(d)\) and let \(Z_p\) be Haar-uniform in the class \(a+p^b\mathbb Z_p\). For \(h\ge0\), put \(V_p(Z_p,h)=\sum_{j=1}^{dh}v_p(Z_p+j)\) and \(C_p(h)=\mathbb E e(\alpha V_p(Z_p,h))\). Values at the finitely many singular points are irrelevant. We show that
\[
 H^{-1}\sum_{h<H}|C_p(h)|^2\longrightarrow0 .
\]
For \(K\ge b\), extend \(B(n)=B_p(n)\), \(0\le n<Q\), periodically to \(\mathbb Z/Q\mathbb Z\). Let \(W(n)=p^b\,1_{n\equiv a\bmod p^b} B(n)\). With the uniform probability measure on \(\mathbb Z/Q\mathbb Z\), define
\[
 C_Q(v)=Q^{-1}\sum_{n<Q}\overline{W(n)}B(n+v\bmod Q).
\]
Its discrete Fourier coefficients have absolute values \(|\widehat W(j)\widehat B(j)|\) for the normalized transform. Finite Parseval twice and the preceding Fourier bound imply
\[
 \sum_{v<Q}|C_Q(v)|^2
  \le Q\sup_j|\widehat B(j)|^2\sum_{j<Q}|\widehat W(j)|^2
  \ll p^b Q^{1-2\epsilon}.
\]
For \(v=dh<Q\), the difference from \(C_p(h)\) is \(O(p^b v/Q)\). In fact if the low residue \(n<Q-v\), all \(n+j\), \(1\le j\le v\), are positive and less than \(Q\); their valuations are fixed by their residues modulo \(Q\). The conditional probability of an excluded residue is at most \(p^b v/Q\), since there are at most \(v\) excluded residues among the entire residue system. On the good ones the complex increment is exactly \(B(n+v)\overline{B(n)}\).

Choose \(1<s<1/(1-2\epsilon)\), letting \(Q=p^K\) be the least such power at least \(H^s\). Eventually \(dH<Q\), so the shifts \(dh\) for \(0\le h<H\) are distinct modulo \(Q\). It follows that
\[
 H^{-1}\sum_{h<H}|C_p(h)|^2\ll_{p,d,\alpha}
       H^{-1}Q^{1-2\epsilon}+(H/Q)^2=o(1).
\]

Now take any nontrivial character of the product of the finite valuation residue groups. Its value at \(N\) is \(U(N)=\prod_p e(\alpha_p e_p(N))\), with at least one nonintegral \(\alpha_p\). For fixed \(h\), the two-time averages of \(U(a+dn)\) tend, uniformly on intervals of length \(X\), to \(\prod_p C_p(h)\). To prove this, exclude any multiple of \(p^J\) among the \(dh\) intervening integers. In \(X\) consecutive indices, each forbidden congruence costs at most \(dX/p^J+1\), even if \(p\mid d\). On the complement the character of the increment is a function of finitely many ordinary residues. Their frequencies converge uniformly on translated intervals by elementary counting. The Chinese remainder theorem makes the \(p\)-adic coordinates independent, with each coordinate conditioned on precisely \(N\equiv a\bmod p^{v_p(d)}\). Let \(J\to\infty\) after \(X\to\infty\) for fixed \(h\). This yields the asserted correlation product. All factors have modulus at most one; the proven Cesàro decay of any one nontrivial factor implies \(H^{-1}\sum_{h<H}|\prod_p C_p(h)|\to0\) by Cauchy–Schwarz. The finite van der Corput inequality is uniform in interval start. Apply it, taking \(X\to\infty\) for each fixed \(H\), then \(H\to\infty\), to obtain the uniform vanishing of the mean of \(U\). Character orthogonality proves the full modular assertion.

## Transfer to binary parity

For the parity sequence \(F(N)=\prod_p(-1)^{s_2(e_p(N))}\) on any nonempty selected subset of primes, repeat the fixed-shift truncation in README.md. For fixed \(h,J,K\), the just-proved modular result applies on each compatible residue class modulo \({\rm lcm}(d,\prod_p p^J)\), uniformly on all intervals. The exceptional \(p\)-adic probability and the exceptional binary-carry probability have exactly the bounds in README.md with a further term tending to zero uniformly in interval start. Therefore each fixed-lag parity correlation converges uniformly to the same constant as before. Its absolute Cesàro average tends to zero by the Thue–Morse correlation contraction and the bounded multiplicity of the cumulative valuation path. Uniform van der Corput gives vanishing of all nontrivial Walsh means, which is the claimed uniformity of all \(2^k\) parity patterns.

The uniform limit supplies a finite bound on the waiting time for each fixed pattern. The original, formally checked elementary realization also proves this consequence without Fourier analysis: its finite test table has bounded length, and the required base residues occur with bounded gaps on the designated progression. For the latter observation, choose finitely many shift representatives from the progression giving all modular vectors; these exist by the checked modular theorem. At every sufficiently divisible base point the factorial exponents add across every representative. Translating this full modular table by the arbitrary base residues gives all residues again within a fixed bounded distance of that base point. The sufficiently divisible base points themselves form a fixed progression.

## Other digital bases and compatibility with ordinary valuation residues

For each selected prime \(p\), independently specify a base \(b_p\ge2\), a digit-sum modulus \(m_p\ge1\) and a valuation modulus \(r_p\ge1\). The pairs
\[
  \big(e_p(N)\bmod r_p,\ s_{b_p}(e_p(N))\bmod m_p\big)=(u_p,v_p)
\]
have uniform translated-interval frequencies on every fixed index progression. Put \(g_p=\gcd(r_p,m_p,b_p-1)\). A pair is possible precisely when \(u_p\equiv v_p\bmod g_p\) at each prime, and the relative frequency of every such joint pattern is
\[
                 \prod_p\frac{g_p}{r_p m_p}.
\]
In particular the digit sums alone are jointly uniform modulo arbitrary integers in independent bases.

For the proof use joint characters \(e(\lambda s_b(w)+\mu w)\), with \(m\lambda,r\mu\) integral. If \((b-1)\lambda\) is integral, \(e(\lambda s_b(w))=e(\lambda w)\) since \(w\equiv s_b(w)\bmod b-1\). Otherwise the generalized sum-of-digits sequence \(T(w)=e(\lambda s_b(w))\) has Fourier contraction on a \(b^K\)-block. Its digit phases \(\theta_j=\lambda+\beta b^j\) obey \(\theta_{j+1}=b\theta_j-(b-1)\lambda\). As above, \(\sup_u|D_b(u)D_b(bu-(b-1)\lambda)|<1\). Thus its normalized finite Fourier coefficients on \(\mathbb Z/b^K\mathbb Z\) are \(O((b^K)^{-\epsilon})\). Its ordinary correlations \(\gamma_\lambda(t)\) exist by high-block cancellation outside the last \(t\) residues. The same cyclic Parseval argument, now without a congruence mask, proves the Cesàro decay of \(|\gamma_\lambda(t)|^2\) by choosing \(Q=b^K\) of size \(H^s\) as above. 

If at least one selected coordinate is nonresonant, the low-valuation-register and \(p\)-adic truncations give the fixed-lag correlation as the expectation of the product of those ordinary digital correlations, with extra unit-modulus factors \(e(\mu D_p)\) and the analogous phases at resonant coordinates. The modular uniformity applies with register moduli \(b_p^K\), even when these overlap among distinct primes. Taking absolute values and retaining just one nonresonant factor suffices for the same bounded-multiplicity argument. Therefore this character's mean vanishes uniformly. If all coordinates are resonant, the character reduces to a modular valuation character and has mean zero unless \(\lambda_p+\mu_p\) is integral at each \(p\). In the latter case its value is identically one. At each prime the surviving frequencies are exactly \(\lambda=-\mu=j/g_p\bmod1\), \(0\le j<g_p\). Fourier inversion gives the compatibility condition and frequency displayed above.
