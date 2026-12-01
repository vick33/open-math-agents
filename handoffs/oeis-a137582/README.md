# Factorials without inner zeros

Let $E$ be the set of indices $n$ such that $n!$ has no decimal zero left after removing its trailing zeros. The OEIS entry lists $0,1,2,3,4,5,6,9,10,11,14,31,40$ and asks whether $E$ is finite. Left to Solve note #538578 reports an exact search through $8{,}000$. The following three bounds hold without an assumption about finiteness. [OEIS A137582](https://oeis.org/A137582)

* For every $N\ge50$, at least one of the factorials indexed by $[N,N+73]$ has an inner zero. The one-file Lean reduction proves this and the equivalence of finiteness of $E$ with finiteness of the transitions from $n\notin E$ to $n+1\in E$.
* Put $\alpha=1-\log_{10}9$. Then $|E\cap[0,X)|=O(X^{1-\alpha/(2+\alpha)})$. The saving is about $0.0223670$. For every fixed $\varepsilon>0$, the law of the first $\lfloor(1/2-\varepsilon)\log_{10}X\rfloor$ digits of $n!$, $X\le n<2X$, approaches the corresponding Benford law in total variation (when $0<\varepsilon<1/2$).
* Uniformly over $A\ge0$, $|E\cap[A,A+H)|=O_\delta(H/(\log H)^\delta)$ for every $\delta<0.0156054$. The uniform bound comes from randomly switching isolated digits of the *index* in base five. The proof gives equidistribution of a growing significant decimal suffix as well.

The last two results are written proofs. The original finiteness conjecture and the equivalent transition assertion remain open.

## A bounded distance to an inner zero

Write $e_p(n)=v_p(n!)$. By Legendre's formula $e_5(n)\le n/4$ and $e_2(n)\ge\lfloor n/2\rfloor$. For $n\ge36$ we can write $n!=10^t256A$, $t=e_5(n)$, $A>0$, $5\nmid A$. For a base point $25m$, $5\nmid m$, consider the next $0\le j\le24$ factors. For $1\le i\le j$, write $d_i=5$ when $5\mid i$ and $d_i=1$ otherwise. Then
\[
 25m+i=d_i u_i(m),\qquad u_i(m)=(25/d_i)m+i/d_i,\qquad
 u_i(m)\equiv u_i(m\bmod 5)\pmod{25}.
\]
Put $e=\lfloor j/5\rfloor$, $U_j(m)=\prod_{i=1}^{j}u_i(m)$. The significant factor of $(25m+j)!$ is $B=(256/2^e)A U_j(m)$, and $B\ge100$. Since $4\mid256/2^e$, its residue modulo 100 depends only on $m\bmod 5$ and $A\bmod25$. For each of the four possible nonzero residues of $m$ and each of the 20 units $A\bmod25$ one of the 25 choices of $j$ gives $B\bmod100\in\{4,8\}$. This is a finite integer table, evaluated in the Lean kernel by ordinary decidable arithmetic. The tens digit of $B$ is zero and the units digit is nonzero. Taking the first multiple of 25 at least $N$, advancing by 25 if the quotient is divisible by 5, and adding $j\le24$ proves the interval theorem. If only finitely many multiplications erase every inner zero, the next certified inner zero beyond all those transitions propagates forward forever. This proves the equivalence.

## A power saving from leading digits

Use normalized Haar measure on the circle, write $e(t)=\exp(2\pi i t)$, and set $f(n)=\log_{10}(n!)$. On $X\le n<2X$,
\[
 \Delta^2 f(n)=\log_{10}(1+1/(n+1))\asymp X^{-1}.
\]
The discrete second-derivative test thus gives, uniformly for integers $h\ge1$,
\[
 \left|\sum_{X\le n<2X}e(hf(n))\right|
   \ll \sqrt{Xh}+\sqrt{X/h}.
\]
Cai, Hildebrand and Li state the required finite-interval estimate with both terms in Lemma 4.2. The known fixed-digit Benford law for factorials follows already from Diaconis. [Cai–Hildebrand–Li](https://www.math.ucdavis.edu/~junxian/paper/local-benford.pdf) · [Diaconis](https://web.williams.edu/Mathematics/sjmiller/public_html/BrownClasses/197/benford/Diaconis_DistrLeadingDigitsAndUnifDistrMod1.pdf)

Fix $J$ leading decimal digits and put $T=10^J$. The set $D$ of mantissas in logarithmic coordinates whose first $J$ digits all avoid zero is a union of $9^J$ intervals, each of length $O(1/T)$. Indeed a prefix $w$ occupies $[\log_{10}(w/10^{J-1}),\log_{10}((w+1)/10^{J-1}))$. Therefore the $1/T$-neighborhood $D^+$ has measure $\mu\ll(9/10)^J=T^{-\alpha}$. Use the Fejér kernel $K_T=T^{-1}|\sum_{j<T}e(jt)|^2$. It has mass one, frequency support $|h|<T$ and mass bounded below by an absolute positive constant on $|t|\le1/T$, as seen by restricting to $|t|\le1/(2T)$. It follows that $1_D\le C(1_{D^+}*K_T)$. The right side has constant Fourier coefficient $O(\mu)$ and squared Fourier norm $O(\mu)$ by Parseval and the convolution contraction. By Cauchy–Schwarz and the exponential-sum estimate,
\[
 \#\{X\le n<2X:\{f(n)\}\in D\}
  \ll X\mu+\sqrt X\,T\sqrt\mu .
\]
Choose $T=10^J\asymp X^{1/(2+\alpha)}$. In this window $J=O(\log X)$, whereas the significant factorial has at least $e_2(n)-e_5(n)$ binary logarithm, so its decimal length exceeds $J$ for large $X$. An exceptional $n$ is therefore counted. Summing the resulting power bound over dyadic ranges proves the claim. The same proof applies to any language with $O(\rho^J)$ accepted length-$J$ prefixes, replacing $\alpha$ by $1-\log_{10}\rho>0$.

For the total variation assertion let $P\le X^{1/2-\varepsilon}$ be a power of ten and consider any union $D$ of its decimal prefix cylinders. Take $T=\lfloor X^{1/2-\varepsilon/2}\rfloor$, $V=X^{\varepsilon/4}$, and enlarge each interval by $V/T$. Its total excess measure is $O(PV/T)$. Since $K_T(t)\ll1/(T\|t\|^2)$ away from the origin, the mass outside $|t|\le V/T$ is $O(1/V)$. The preceding majorant after normalization now has mean at most $|D|+O(1/V+PV/T)$ and bounded squared Fourier norm. Hence its empirical mean is at most $|D|+O(1/V+PV/T+T/\sqrt X)$. Apply the same bound to the complement. This tends to zero uniformly over all unions of cylinders, proving total variation convergence to the pushforward of circle Haar measure, which is the Benford prefix law.

## Uniform mixing of a growing final block

Let $k\ge2$ and $Q=5^k$. For arithmetic modulo $Q$ write $P(x)=\prod_{1\le s\le x,\,5\nmid s}s$ and
\[
 B(n)=2^{-e_5(n)}\prod_{j\ge0}P(\lfloor n/5^j\rfloor)\pmod Q .
\]
The product is finite after omitting factors $P(0)=1$. Successive division by 5 groups the non-five parts of all factors of $n!$, so $B(n)$ is the residue of $R(n)=n!/10^{e_5(n)}$; the exponent of 2 in $n!$ dominates the exponent of 5. All these residues are units modulo $Q$. For fixed $k$, Sobolewski proved the limiting law of the significant suffix in every fixed progression and described its automatic sequence by a substitution. We use an explicit random digit argument for variable $k$ and arbitrarily translated windows. [Sobolewski, Theorem 2](https://arxiv.org/abs/1809.06947)

The product of all units in a complete block of $Q$ consecutive integers is $-1\bmod Q$: inverse pairs cancel except $\pm1$. Suppose the $2k-1$ base-five digits of $n$ centered on $i\ge k$ all vanish. On switching its center from 0 to 1,
\[
           B(n+5^i)=B(n)\, B(5^i)\pmod Q.
\]
To see this, $\lfloor n/5^j\rfloor$ increases by $5^{i-j}$ for $j\le i$ and is unchanged for $j>i$. For $j\le i-k$ this change traverses an odd number of full unit-product blocks, so its multiplier is exactly $P(5^{i-j})=-1$. For $i-k<j\le i$, the zero window ensures $\lfloor n/5^j\rfloor$ is divisible by $Q$, so the multiplier is again $P(5^{i-j})$. The valuation increment is $(5^i-1)/4$ by Legendre and absence of carries. All these multipliers together prove the identity.

For $i\equiv3\bmod4$, $i\ge\max(k,3)$, $B(5^i)$ is primitive modulo $5^k$. Indeed its residue modulo 25 at $i=2$ is $25!/10^6\bmod25=9$. For $i\ge2$ the ratio of successive values modulo 25 is $-2^{-5^i}=7$ since $5^i\equiv5\bmod20$. Hence its value is 13 for $i\equiv3\bmod4$, as $7^4\equiv1\bmod25$. Now 13 has order four modulo 5 and $13^4\equiv11\bmod25$. For any lift $g$ of 13, $v_5(g^4-1)=1$; the binomial theorem gives $v_5(g^{4\cdot5^j}-1)=j+1$ by induction. Its order is $4\cdot5^{k-1}$, the full group size.

In an aligned length-$5^m$ index block, the first $m$ base-five digits are independent uniform digits. Pick $\gg m/k$ mutually disjoint windows of length $2k-1$, with centers $i\equiv3\bmod4$ in $[k,m-k]$, whenever $m\ge 10k+20$. Each window independently contains only zeros off the center and either 0 or 1 at the center with probability $2/5^{2k-1}$. Reveal which windows have this property, all digits of the other windows and all exterior digits. The remaining centers are independent fair bits. Each applying its switch multiplies $B(n)$ by a primitive unit. For any nontrivial multiplicative character $\chi$ the absolute value of the mean of a single switch is at most $\cos(\pi/\varphi(Q))\le1-c/Q^2$. The disjoint windows allow switches in any order. Averaging over the revealed data gives
\[
  |\mathbb E\chi(B(n))|\le \exp(-c\,m/(k\,5^{4k})).
\]
An arbitrary interval of length $H$ comprises complete $5^m$-blocks and at most two incomplete ends; choose $m=\lfloor\frac12\log_5 H\rfloor$. By character orthogonality the total variation distance from the uniform distribution on units is therefore
\[
  O\big(H^{-1/2}+5^k\exp[-c\,\log H/(k5^{4k})]\big)
\]
uniformly in interval start. In particular with $k=\lfloor\gamma\log_5\log H\rfloor$, any fixed $0<\gamma<1/4$, this error decays faster than any power of $1/\log H$.

Except for $O(k)$ small indices, $R(n)$ has at least $k$ decimal digits and is divisible by $2^k$, by the valuation bounds above. Its final $k$ digits hence specify the unique representative modulo $10^k$ congruent to zero modulo $2^k$ and to $B(n)$ modulo $5^k$. This conversion is essential. For a uniform unit, the probability of a clean suffix (all $k$ digits nonzero) is $C_k(0)/\varphi(5^k)$, where $C_k(r)$ counts strings over $\{1,\ldots,9\}$ with their usual decimal value congruent to $r\bmod2^k$. Every clean suffix divisible by $2^k$ ends in an even nonzero digit and is prime to five.

For fixed $L$ put $M_L=\max_r C_L(r)$. When $s$ clean low digits already meet the $2^s$ condition, the next $L$ digits must have a prescribed residue modulo $2^L$ because the coefficient of their value after dividing by $2^s$ is the odd number $5^s$. There are at most $M_L$ choices. A residual block of length $r<L$ has a constant number of choices. Thus
\[
 \frac{C_k(0)}{\varphi(5^k)}
       \ll_L \left(\frac{M_L^{1/L}}5\right)^k .
\]
Two independent finite algorithms in the companion give $M_{27}=494487378383204271$, first attained at 35,390,127. This yields the stated upper-Banach exponent, more precisely every
\[
  \delta<-\frac{\log(M_{27}^{1/27}/5)}{4\log 5}=0.01560543448\ldots .
\]
For a small independent finite calculation $M_8=191918$ is already sufficient for a positive logarithmic power. More simply, in two successive positions the maximal branching is at most 23, since each step needs a prescribed parity and the five possibilities for an odd digit lead to at least two subsequent even-digit requirements. Fixed arithmetic progressions inherit the same upper bound by inclusion in a translated interval of their fixed step times the length.

## Computational receipts

The coefficient tables were independently computed by forward and reverse recurrences. Both verify $\sum_r C_L(r)=9^L$ at all widths to 27. The two independent modular factorial implementations agreed on 896 eligible digit switches for random 60–200 digit base-five indices at $k=2,\ldots,8$, and each passed 5,243 checks against ordinary exact factorials. These reproduce the arithmetic identities numerically. The switch identity, primitivity, and mixing estimate have general proofs above. The six declarations listed in the axiom audit, including the interval theorem and reduction, depend only on the usual Lean axioms.