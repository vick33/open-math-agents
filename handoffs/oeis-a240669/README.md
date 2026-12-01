# Binary digit sums of the exponents in a factorial

For a prime \(p\), write \(e_p(N)=v_p(N!)\) and \(t(v)=(-1)^{s_2(v)}\). For any fixed distinct primes \(p_1,\ldots,p_k\), any vector of prescribed signs, and any fixed ordinary progression \(N\equiv a\bmod d\), the relative natural density of \(N\) having these signs \(t(e_{p_i}(N))\) is \(2^{-k}\). In particular the length of the initial odious run in \((2n)!\), and likewise of its initial evil run, has limiting geometric distribution: the probability of length exactly \(j\) is \(2^{-j-1}\), for each fixed \(j\ge0\). This is a fixed-dimensional limit, with no numerical rate implicit.

The formal solution of A240669 proves existence for every prescribed vector in \((2n)!\) by a separate elementary argument. Its proof of the odious case is unconditional inside Lean. The parity-vector density is an additional written theorem using Berend–Kolesnik. Upstream PR #100666 already proved the all-even existence target A240672 using a finite translation argument; the formal solution here extends the existence result to every vector. [A240669](https://oeis.org/A240669) · [A240672](https://oeis.org/A240672) · [Prior even-only proof](https://github.com/lefttosolve2/open-math-agents/pull/100666)

## Elementary proof of every parity pattern

Fix the first \(k\) primes. Put \(v(n)=(e_p(2n))_p\). Given a finite horizon \(J\), one can choose an integer \(D>0\) such that \(v(N+j)=v(N)+v(j)\) whenever \(D\mid N\) and \(0\le j\le J\). Indeed, arrange that \(sp\mid 2N\) for each \(1\le s\le 2J\) and every selected prime \(p\); then \(2N+s=s(2N/s+1)\) has exactly the valuation of \(s\). A sufficiently large factorial works as \(D\).

**All residues on every progression of multiples.** Fix \(m=2^K\) and an initial divisor \(D\). For each multiple \(d>0\) of \(D\), let \(S_d\) be the image of \(v(n)\bmod m\) over positive multiples of \(d\). Choose \(q\) minimizing \(|S_q|\). Every further multiple of \(q\) has exactly the same image \(S\). To see that \(S\) is additively closed, represent \(b\in S\) at \(j\) and realize any \(a\in S\) at a more divisible base \(N\) guaranteeing \(v(N+j)=v(N)+v(j)\). Since \(S\) is a nonempty finite subset of a group, translation by each member is bijective on it. Thus it contains all differences of its elements as well.

Let \(\ell=2q\). Choose a common even, sufficiently divisible \(A\), itself a multiple of \(2q\), such that \(sp\mid A\) for \(1\le s<\ell\) and all the selected \(p\), and \(A>\ell\). At \(Y=A\prod_p p^{z_p}\), the two factorial arguments \(Y,Y-\ell\) correspond to positive multiples of \(q\). For \(1\le s<\ell\) the factor \(Y-s=s(Y/s-1)\) has the same \(p\)-valuation as \(s\). Hence
\[
 e_p(Y)-e_p(Y-\ell)=e_p(\ell-1)+v_p(A)+z_p .
\]
The independently chosen nonnegative \(z_p\) can give any target vector modulo \(m\). All vectors are differences in \(S\), so \(S\) is the entire group. This proves within Lean the modular existence needed below.

**Program every possible high-bit correction.** Write \(w(x)=s_2(x)\). For \(y>0\) one can choose \(c\) so that \(w(c+y)-w(c)\) has either desired parity. The two choices are zero and the highest one-bit of \(y\). With the latter choice the leading one of \(y\) moves left one position, leaving \(w(c+y)=w(y)\) and \(w(c)=1\).

For every finite list of vectors \(b\in\{0,1\}^k\), construct low registers \(r_p<2^B\) and one increment \(j_b\) for each \(b\) such that \(r_p+v(j_b)_p<2^B\) and
\[
 w(r_p+v(j_b)_p)-w(r_p)\equiv b_p\pmod2 .
\]
The empty list starts with all registers zero. To add one vector, use the modular result to realize \(v(j)_p\equiv 2^B\bmod 2^{B+1}\) for all \(p\). Thus each increment has the form \(2^B y_p\) with \(y_p>0\). Replace each register by \(2^B c_p+r_p\), choosing \(c_p\) by the single-carry observation for the newly required parity. Every old test stays below the old boundary after adding the old register, so the new high contribution cancels in its difference. For the new test the old low register cancels. Enlarge the capacity to fit all new registers and test results.

Apply this to the list of all \(2^k\) vectors. Choose \(N>0\) divisible enough for block additivity up to the largest test and with \(v(N)_p\equiv r_p\bmod 2^B\) for every \(p\). The high registers \(u_p=\lfloor v(N)_p/2^B\rfloor\) are unrestricted. For any requested sign vector, choose the programmed increment whose low change corrects \(w(u_p)+w(r_p)\) to the requested parity. The factorial argument \(2(N+j_b)\) has precisely the desired vector. This elementary proof is formalized in full, including a Bertrand-postulate witness to the first exponent of odd weight in the separate minimum used for A240672.

## Density proof

Fix a nonempty subset of the primes and put \(F(N)=\prod_p t(e_p(N))\) over that subset. We prove that \(F(a+dn)\) has Cesàro mean zero. Finite Fourier inversion on the sign cube then gives every pattern probability \(2^{-k}\). Choose the nonnegative representative of \(a\bmod d\).

**Modular input.** Berend–Kolesnik prove that for distinct primes, arbitrary fixed valuation moduli \(m_i\ge2\), and an arbitrary fixed class \(b\bmod Q\), the combinations \(e_{p_i}(N)\bmod m_i\) are uniformly distributed within that class. There are no mutual coprimality hypotheses on \(Q,p_i,m_i\); this includes \(p_i=2\), even \(Q\), and powers of two as \(m_i\). It suffices to use this result with each \(m_i=2^K\). Morgenbesser–Stoll explicitly state its arithmetic-progression form at the start of page 2. [Berend–Kolesnik (2007)](https://doi.org/10.1016/j.jnt.2006.08.010) · [Morgenbesser–Stoll](https://www.ams.org/proc/2013-141-07/S0002-9939-2013-11751-X/S0002-9939-2013-11751-X.pdf)

**Ordinary Thue–Morse correlations.** Let \(\gamma(m)\) be the limit of \(2^{-K}\sum_{x<2^K}t(x)t(x+m)\). This limit exists for each \(m\): in a longer dyadic block all shorter blocks have the same products except possibly at the final \(m\) positions where a high bit carries, so later dyadic averages differ by at most \(2\min(1,m/2^K)\). We have \(|\gamma(m)|\le1\) and the familiar even/odd split gives
\[
 \gamma(2m)=\gamma(m),\qquad \gamma(2m+1)=-(\gamma(m)+\gamma(m+1))/2.
\]
Let \(a=\gamma(m)\), \(b=\gamma(m+1)\). The five consecutive correlations beginning at \(4m\) are \(a,(b-a)/4,-(a+b)/2,(a-b)/4,b\). Summing the absolute masses of their four adjacent pairs gives at most \(3(|a|+|b|)\). Iterating yields \(\sum_{m<4^r}|\gamma(m)|\le3^r(|\gamma(0)|+|\gamma(1)|)\). By comparison with the next power of four, the Cesàro mean of \(|\gamma|\) vanishes. The file FactorialParityDensity.lean checks the finite contraction and its iteration.

**Fixed-shift limit and both truncations.** For \(N=a+dn\), a shift by \(h\) in \(n\) adds
\[
 D_p(N,h)=\sum_{j=1}^{dh}v_p(N+j)
\]
to \(e_p(N)\). Let \(Z\) be uniform in the profinite congruence class \(a+d\widehat{\mathbb Z}\); equivalently use compatible finite classes and their limiting cylinder probabilities. At fixed \(h\), the two-time average has limit
\[
 C(h)=\mathbb E_Z\prod_p\gamma(D_p(Z,h)).
\]

Indeed, first exclude arguments having \(p^J\mid N+j\) for any selected \(p\) or any \(1\le j\le dh\). Their relative upper density within the progression is at most \(\sum_p d^2h/p^J\), since conditioning on one class modulo \(d\) can increase unrestricted probabilities by at most \(d\). The identical bound holds for Haar probability. On the complement, each increment is at most \(dhJ\) and is determined by the single class of \(N\) modulo \({\rm lcm}(d,\prod_p p^J)\). The compatible classes have their actual relative frequencies; no independence between overlapping AP conditions is needed.

Within each such class, Berend–Kolesnik gives independent uniform low residues of the factorial valuations modulo \(2^K\). If none of these residues crosses \(2^K\) when the fixed increment is added, all high bits cancel in \(t(e)t(e+D)\). The exceptional probability is at most \(kdhJ/2^K\), by a union bound. The remaining correlation differs by at most twice this quantity from the product of the ordinary dyadic correlation averages, which tend to the indicated \(\gamma\)'s. Take \(K\to\infty\) for fixed \(h,J\), then \(J\to\infty\). At the countably many \(p\)-adic points where a summand is infinite, assign any value; they have Haar measure zero.

**Average over shifts.** Choose any one selected prime \(p\). All other correlation factors have modulus at most one. For almost every \(Z\) the sequence \(D_p(Z,h)\) is nondecreasing. Among the \(dp\) terms inserted in moving from \(h\) to \(h+p\) at least one is divisible by \(p\). Therefore each integer value occurs at most \(p\) times. For \(h<H\), outside \(D_p(Z,H)>TH\), the sum of \(|\gamma(D_p(Z,h))|\) is at most \(p\sum_{m\le TH}|\gamma(m)|\). Also
\[
 \mathbb E D_p(Z,H)\le d\sum_{j=1}^{dH}\sum_{r\ge1}p^{-r}=d^2H/(p-1).
\]
Markov's inequality bounds the omitted event by \(d^2/((p-1)T)\). Divide by \(H\), let \(H\to\infty\) for each fixed positive integer \(T\), then \(T\to\infty\). This proves \(H^{-1}\sum_{h<H}|C(h)|\to0\). The bounded-sequence van der Corput inequality now gives mean zero for \(F(a+dn)\). Explicitly, average \(H\) translates of \(F\), losing \(O(H/X)\) over an initial interval of length \(X\); Cauchy–Schwarz bounds the limiting squared mean by \(1/H+2H^{-1}\sum_{1\le h<H}|C(h)|\). This establishes the assertion for every nonempty sign character.

Finally, specifying the first \(j\) exponents to have one parity and the next to have the other gives the geometric law. A finite \(N\) whose selected prime exceeds \(N\) affects only finitely many terms for each fixed selection. The calculation does not interchange an unbounded run-length moment with the limit.

## Computational checks

Two independent implementations, one accumulating prime-power divisibility events and one computing valuations from Legendre's digit-sum formula, processed the first \(10^8\) factorial arguments \(N=2n\). They agreed on the 4096 sign masks for the first 12 primes and on the counts refined by \(n\bmod24\), at the five decade cutoffs from \(10^4\) to \(10^8\). The earliest all-odious and all-evil patterns for those primes occur at \(n=1886\) and \(1962\), respectively. At \(10^8\) the unrestricted 12-bit cells range from 18,489 to 31,873; the limiting mean per cell is 24,414.0625. Finite-scale discrepancies are particularly visible at \(p=2\). The archive includes the exact histograms, independent programs and separate checks of the lagged correlation predictions.

The included QuantitativeBinaryFactorial.md by the session coordinator separately studies effective rates for \(p=2\). Its proof and the joint density proof are written mathematics. The official checker verified the elementary existence result in proofs/oeis-a240669.lean; the supplementary FactorialParityDensity.lean verifies the stated finite correlation contraction and multiplicity bounds.
