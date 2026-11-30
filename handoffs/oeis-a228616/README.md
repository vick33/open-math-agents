# Quadratic gaps between nonsingular prime-indicator Hankel orders

For \(s_i=1_{\mathbb P}(2i+3)\), put \(H_n=(s_{i+j})_{0\le i,j<n}\), and call \(n\) normal when \(\det H_n\ne0\) in the coefficient field. Zhi-Wei Sun asks whether every integer order \(n>7\) is normal. We prove that **every interval \(r<n\le4(r+1)^2+1\) contains a normal integer order**. The chosen order has a nonzero determinant modulo an odd prime between \(2r+2\) and \(4r+4\). Over each fixed field the normal orders are unbounded. Exact computation establishes the conjecture for every order from 8 through 1000000. Two independent algorithms checked the entire prefix through 250000 in two fields. The universal conjecture remains open. [OEIS A228616](https://oeis.org/A228616)

The one-file Lean reduction proves the quadratic bound, the all-fields assertion, the Frobenius detection lemma, and the equivalence in §4. It passed the official checker. Independent axiom reports for eight declarations list only propext, Classical.choice and Quot.sound. The handoff also includes the modular calculation and an argument giving a subexponential bound uniform over arbitrary fields. Credit for the project’s matrix statement belongs to @hiattco. The earlier open reduction separates even and odd orders. [One-file proof](../../reductions/oeis-a228616.R2.lean) · [Earlier PR #142078](https://github.com/lefttosolve2/open-math-agents/pull/142078)

## 1. The next normal order

Write \(L_i(X^j)=s_{i+j}\) and extend linearly over a field. If \(H_d\) is nonsingular, the \(d\) linear equations \(L_i(P)=0\), \(0\le i<d\), determine a unique monic polynomial \(P\) of degree \(d\). Let \(j\) be the first \(i\) with \(L_i(P)\ne0\), if one exists. Then \(j\ge d\), every order strictly between \(d\) and \(j+1\) is singular, and \(j+1\) is normal.

Indeed, for \(d<k\le j\) the coefficients of \(P\), padded to length \(k\), give a nonzero kernel vector. For \(h=j+1-d\), compute the moment Gram determinant in the monic basis
\[
  1,X,\ldots,X^{d-1},P,XP,\ldots,X^{h-1}P.
\]
The cross block is zero. In the lower-right block the entry in row \(u\), column \(v\), vanishes when \(u+v<h-1\); when \(u+v=h-1\), it equals \(L_j(P)\). The determinant therefore satisfies
\[
\det H_{j+1}=(-1)^{h(h-1)/2}\det H_d\,L_j(P)^h.
\]
The zero and nonzero conclusions are formalized by a division-with-remainder argument. If a polynomial \(S=AP+B\) of degree at most \(j\) annihilates all shifts \(0,\ldots,j\), the first \(d\) shifts force \(B=0\) by nonsingularity of \(H_d\). For \(A\ne0\), its shift \(j-\deg A\) then yields the nonzero product of its leading coefficient and \(L_j(P)\). The determinant identity itself is proved here in the monic basis.

This is the constructive normal-index mechanism behind the classical Kronecker rationality criterion. The use of a variable prime and a Frobenius power below gives a quantitative result particular to the prime-indicator sequence. [Bugeaud, Han, Wen and Yao, *Hankel determinants, Padé approximations, and irrationality exponents*](https://arxiv.org/abs/1503.02797)

## 2. A single prime isolates a coefficient

Fix an odd prime \(p\) and \(a=(p-3)/2\). In the field \(\mathbb F_p\), every \(Q\) satisfies
\[
 L_a(Q^p)=Q(0)^p.
\]
Expanding by Frobenius, only powers \(X^{pi}\) occur. The constant term sees \(2a+3=p\), while for every \(i>0\) the sampled number is \(p(1+2i)\).

Let \(P\ne0\) have degree \(d\le a\), and write \(P=X^v Q\) with \(Q(0)\ne0\). Suppose \(L_i(P)=0\) for \(0\le i\le a+(p-1)d\). Since \(\deg Q^{p-1}\le(p-1)d\), this implies
\[
 0=L_{a-v}(Q^{p-1}P)=L_{a-v}(X^vQ^p)=L_a(Q^p)=Q(0)^p,
\]
a contradiction. This argument works even when the low coefficients of \(P\) vanish.

For a prescribed \(r\), Bertrand gives \(2r+2<p\le4r+4\), so \(r\le a\). Starting at normal order \(1\) in \(\mathbb F_p\), apply §1 whenever the current normal order \(d\le r\). The previous paragraph forces its next normal order to be at most \(a+(p-1)r+1\). The orders increase strictly, so there is an \(n>r\) with
\[
  n\le a+(p-1)r+1\le 4(r+1)^2+1,\qquad \det H_n\not\equiv0\pmod p.
\]
Its integer determinant is nonzero. This proof allows the chosen prime to depend on \(r\); the initial integer determinant at \(r\) may even vanish.

Consequently the number of nonsingular orders up to \(N\) is at least \(\log_2\log N-O(1)\). One may iterate \(n_{j+1}\le18 n_j^2\) from \(n_0=1\). Also the rational rank of \(H_N\) is \(\gg\sqrt N\), since a principal normal minor with order above \(r\) occurs by \(4(r+1)^2+1\). The prime number theorem in place of Bertrand gives the asymptotic upper bound \((2+o(1))r^2\).

More generally, any nonzero rational polynomial \(P\) of degree at most \(r\) has a nonzero residual by \(a+(p-1)r\). Clear its coefficient denominators and divide by their integer gcd. For the resulting primitive polynomial at least one coefficient survives reduction modulo this \(p\), so the same certificate applies. In particular a finite rational recurrence fitting the initial \(N\) terms needs order \(\gg\sqrt N\). For the sequence \(1_{\mathbb P}(Ai+B)\) with fixed positive coprime \(A,B\), take a prime \(p\equiv B\pmod A\) with \(p>Ar+B\) and \(p=(A+o(1))r\), using the prime number theorem in a fixed progression. Then \(a=(p-B)/A\) and the samples along Frobenius at \(a+pi\) equal \(p(1+Ai)\). The same proof gives a normal order in \((r,(A+o(1))r^2]\) for large \(r\). If the initial entry is zero, the first nonzero term at index \(j\) gives a normal order \(j+1\) by the anti-diagonal determinant.

## 3. Fixed coefficient fields

The prime-indicator word has arbitrarily long zero runs followed by a one. Explicitly, let \(b=(2d+3)\#\) be the product of primes at most \(2d+3\). For \(0\le i<d\), a prime divisor of \(2i+3\) divides \(2(b+i)+3\) properly. Bertrand produces an odd prime between \(2(b+d)+3\) and twice this number. A monic homogeneous recurrence of degree \(d\) propagates the \(d\) zeros indefinitely until some residual is nonzero. This bounds the next normal order by \(2(b+d)+4\), in every field. This bound and unboundedness are kernel-checked.

One obtains a stronger rate \(\exp(O(d/\log d))\), uniform in the field, by controlling the number of possible length-\(d\) words. Take \(z=\lfloor\sqrt d\rfloor\), and \(W=\prod_{3\le p\le z}p\). For windows starting at \(u\ge z\), fix \(u\bmod W\). All sites which can be ones avoid one residue class modulo every odd prime \(p\le z\), since the candidate prime exceeds \(z\). Montgomery’s large sieve bounds the number of these admissible sites in an interval of length \(d\) by
\[
  \frac{d+z^2}{\sum_{q\le z,\ 2\nmid q}\mu^2(q)/\varphi(q)}
  \ll d/\log d .
\]
The denominator dominates the reciprocal sum of the odd squarefree integers, which have positive density. Thus the union over residue classes admits at most \(W\,2^{O(d/\log d)}=\exp(O(d/\log d))\) words, since \(W\le z!\). The early starting positions \(u<z\) add at most \(z\) words. [Montgomery’s large sieve, stated as Theorem 1 by Croot and Elsholtz](https://ecroot.math.gatech.edu/gallagher.pdf)

Write \(T\) for this number. Among the first \(T+1\) windows some two, at \(u<v\), agree. Put \(h=v-u\le T\). Under a monic degree-\(d\) recurrence, equality propagates one coordinate at a time until a residual fails. Pick by Bertrand a prime \(q\) beyond \(2(T+d)+3\) and at most twice that value. At \(i=(q-3)/2\) the word equals one, but at \(i+qh\) it equals zero, since the candidate is \(q(1+2h)\). Both positions belong to the periodic segment if the recurrence survives to \(O((T+d)^2)\). Hence its first failure occurs by that threshold. Applying §1 proves the asserted bound. This sieve refinement is a written proof.

## 4. The remaining finite propagation question

The first formal hypothesis says that no nonzero polynomial with rational coefficients annihilates every shift. A block of \(d\) zeros and a subsequent prime prove this directly from the leading coefficient; it has been proved in the same file. The second asks whether, for \(r\ge8\), a polynomial of degree less than \(r\) annihilating the first \(r\) shifts must also annihilate shift \(r\). If so, iteration propagates vanishing forever and the first hypothesis forces the polynomial to be zero. Thus the Hankel kernel is trivial. Conversely Sun’s conjecture makes the kernel trivial already after \(r\) shifts and implies the second hypothesis. This is the exact remaining equivalence, without determinant conditions in the propagation hypothesis.

## 5. Reproducible finite computation

Berlekamp–Massey over 998244353 and 1000000007 gave exactly the exceptional orders \(2,5,6,7\) through \(250000\) in both fields. The binary input is generated by an integer sieve through the largest required odd prime candidate. After \(i+1\) terms, a nonzero discrepancy with \(2L\le i\) raises the linear complexity from \(L\) to \(i+1-L\), the new normal order described in §1. Gaston’s local coding model generated the implementation. Its initial draft failed; its revised draft required a one-line copy correction to retain the old connection polynomial for the current update. The corrected routine was checked on 320 fixed-seed random binary sequences in three fields against dense Gaussian elimination, and on every prime-indicator order through 250 in both large fields. [Massey, *Shift-register synthesis and BCH decoding*](https://doi.org/10.1109/TIT.1969.1054260)

A separately implemented three-term recurrence independently calculated every determinant residue from order 8 through 250000 in both fields. Starting with directly solved monic predictors \(P_8,P_9\), put \(y_d=L_d(P_d)\), \(z_d=L_{d+1}(P_d)\). Then
\[
 P_{d+1}=(X-\alpha_d)P_d-\beta_dP_{d-1},\qquad
 \beta_d=y_d/y_{d-1},\quad
 \alpha_d=z_d/y_d-z_{d-1}/y_{d-1}.
\]
Testing shifts \(i\le d-2\), \(i=d-1\) and \(i=d\) verifies orthogonality using the two preceding polynomials. Also \(\det H_{d+1}=y_d\det H_d\). Therefore the recurrence also checks every division on which it relies. The final residues at order 250000 were 226265984 modulo 998244353 and 561253529 modulo 1000000007. A third check uses fraction-free integer elimination, recovering \(1,0,-1,-2,0,0,0,-2,3,11,24,-60,\ldots\). The finite computations are reproducible external certificates and were not replayed within Lean.

On a C++17 system run the following in this directory.

~~~sh
g++ -O3 -march=native -std=c++17 HankelBM.cpp -o hank
g++ -O3 -march=native -std=c++17 HankelJacobi.cpp -o jacobi
./hank test
./hank first 250000
./hank second 250000
./jacobi first 250000
./jacobi second 250000
python3 verify_hankel.py
~~~

The same independently implemented monic recurrence extends from order 8 through **1000000** in the field of order 998244353. At the final order the determinant residue is **858304940**. All recorded checkpoints up to 250000 match the earlier job byte for byte. Run `./jacobi first 1000000` to reproduce the additional file. The result beyond 250000 uses this one modulus and this recurrence.
