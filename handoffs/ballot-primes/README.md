# How many primes have balanced binary suffixes?

Write the ordinary binary expansion of a prime from right to left. Start at zero, add one at each 1, and subtract one at each 0. Call the prime a ballot prime if the height never goes below zero. This is Gennady Eremin's A350577. The first bit of every odd prime contributes a positive step. With \(A(X)\) denoting the count through \(X\), we obtain

\[
 \boxed{\quad A(X)\sim 2\sqrt{2/\pi}\,
          \frac{\pi(X)}{\sqrt{\log_2 X}}\quad}.
\]

The rescaled digit path of a uniformly chosen ballot prime converges to the standard Brownian meander. In particular its final excess, divided by \(\sqrt{\log_2 X}\), has limiting tail \(e^{-z^2/2}\) for \(z\ge0\). Its low bits have a different and explicit law. Among ballot primes the limiting proportions congruent to 1 and 3 modulo 4 are \(1/4\) and \(3/4\), respectively. The general low-bit law holds in total variation on every block of \(o(\log X)\) bits.

Gennady Eremin defined the sequence and @Alienchisel contributed the project statement. @YizhiJiao's earlier project work used prescribed digits and Thorner–Zaman to establish infinitude in a written argument and reduce the problem in Lean. The sharp frequency, the path limit and the uniform two-ended digit formulas below extend that work. Bourgain and Swaenepoel established much more general prescribed-digit theorems; our argument requires strong moment error bounds on the free digits and uses a separate elementary Fourier estimate for them. [OEIS A350577](https://oeis.org/A350577) · [Project statement and discussion](https://lefttosolve.com/p/oeis-a350577) · [Prior reduction #128151](https://github.com/lefttosolve2/open-math-agents/pull/128151) · [Bourgain](https://arxiv.org/abs/1307.0398) · [Swaenepoel](https://doi.org/10.1112/plms.12314)

## Prescribed digits at both ends

Fix a radix \(b\ge2\) and assign a score \(g(e)\in\{-1,0,1\}\) to each digit. Suppose the number of plus digits equals the number of minus digits and is positive. Write \(\sigma^2=b^{-1}\sum_e g(e)^2\). Ordinary independent uniform digits give a symmetric walk \(S_j\) with step variance \(\sigma^2\); a digit with score zero holds the walk at its current height.

Consider the \(n\)-digit integers with a specified block of \(r\ge1\) **least significant** digits and a specified block of \(d\ge1\) **most significant** digits. The leading digit must be nonzero and the units digit coprime to \(b\). In addition one may require membership in any reduced residue class modulo \(L\) coprime to \(b\). We allow \(r+d+\log L=o(n)\), with the prime divisors of \(L\) in a fixed finite set. Put \(N=n-r-d\). For all our uniform statements, one can fix any upper bound \(u_n=o(n)\) on \(r+d+\log L\); the error tends to zero uniformly in every remaining choice. This includes \(L=1\).

Read each block in increasing order of digit significance. If the low block crosses below zero, the cylinder contains no ballot prime. Otherwise let \(h\) be its final height. Write \(D\) for the largest deficit of any initial segment of the high block, including its empty segment at height zero. The proportion of the primes in this cylinder satisfying the full ballot condition equals
\[
 \Pr(D-h\le S_N<D+h+2)
 +o\big(\Pr(-h\le S_N<h+2)\big).                                      \tag{1}
\]
The error is absolute on the scale of survival at height \(h\); the leading term can be much smaller when the final block has an exceptionally large deficit. The denominator (the total number of primes in the cylinder) is asymptotic to \(b^{n-d}/[\varphi(Lb^r)n\log b]\).

For binary digits, a fixed low block ending at height \(h\), and high-block deficits \(D/\sqrt N\to z\ge0\), the proportion is asymptotic to \((h+1)\sqrt{2/(\pi N)}e^{-z^2/2}\). The same formula holds for \(h=o(\sqrt N)\), uniformly for bounded \(z\), with \(e^{-D^2/(2N)}\) in place of its limit. A prescribed string of order \(\sqrt n\) leading digits can therefore affect the leading constant. For fair digits the band in (1) is exact at every finite \(N\).

For global counts in base \(b\), let \(\rho_+\) and \(\rho_0\) be the fractions of invertible units digits carrying a plus or a zero. The all-\(X\) asymptotic as a fraction of all primes is
\[
 \frac{\sqrt{2/\pi}\,(2\rho_++\rho_0)}
      {\sigma\sqrt{\log_b X}}(1+o(1)) .                               \tag{2}
\]
If both fractions vanish, any qualifying prime divides \(b\). The formula with positive constant holds in each additional reduced class modulo \(L\) described above, as a fraction of the primes in that class. It includes a comparison of the zero/nonzero digit rather than a binary parity assumption on \(b\).

## The killed fair walk

Let \(B_s(h)=\{\min_{0\le i\le s}(h+S_i)\ge0\}\) and write \(P_s(h)=\Pr(B_s(h))\). Reflect the part of a path before its first visit to \(-1\) about that level. Paths from \(h\) to \(y\ge0\) that visit \(-1\) correspond to unconstrained paths from \(-h-2\) to \(y\). With stay steps, fix a bijection between plus and minus digits and leave zero digits alone. Thus for every \(D\ge0\),
\[
 \Pr(B_s(h),h+S_s\ge D)=\Pr(D-h\le S_s<D+h+2).                       \tag{3}
\]
The central local limit theorem, including lattice spacing 2 when there are no stays, yields
\[
 P_s(h)\asymp_b \min(1,(h+1)/\sqrt s),\qquad
 P_s(h)\sim (h+1)\sqrt{2/\pi}/(\sigma\sqrt s)
       \quad(h=o(\sqrt s)).
\]
Indeed the band contains \(2h+2\) integers for lattice spacing one and exactly \(h+1\) attainable parities for spacing two. For \(h\gtrsim\sqrt s\) the central limit theorem gives the lower bound. We also use the local upper bound \(\sup_y\Pr(S_s=y)\ll_b 1/\sqrt s\). Consequently any interval \(J\) of real length \(w\) satisfies
\[
 \Pr(B_s(h),h+S_s\in J)
 \ll_b P_s(h)\,(w+1)/\sqrt s.                                         \tag{4}
\]
To see this, stop at \(\lfloor s/2\rfloor\), paying only \(P_{\lfloor s/2\rfloor}(h)\ll_b P_s(h)\), then drop the barrier and apply the local upper bound to the independent remaining walk.

## The distribution of the middle digits of primes

In the rest of the proof use logarithmic prime weights \(\log p\). On one cylinder every prime lies between \(b^{n-1}\) and \(b^n\), so the ratio of any two such weights is \(1+O_b(1/n)\). This yields an asymptotically equivalent uniform prime probability, including on any subevent. Set \(X_0=b^n\); the given high word specifies an interval \(I\) of length \(H=b^{n-d}=X_0^{1-o(1)}\). Changing the inclusion of interval endpoints changes each weighted count by \(O(\log X_0)\), negligible on every scale used below.

Let \(\kappa=\min_{p\mid b}\log(p^{v_p(b)})/\log b>0\). Fix \(0<\lambda<\min(1/10,\kappa/10)\), \(\alpha=\lambda/5\), \(m=\lfloor\alpha N\rfloor\), \(K=\lfloor(1-\lambda)N\rfloor\). Freeze the first \(m\) of the \(N\) free digits. The old and new low constraints and the extra class combine by CRT into one reduced residue modulo \(q_0=L b^{r+m}\). The high word still specifies \(I\).

**Middle-digit estimate.** Uniformly in this cylinder and in any fixed number \(s\) of distinct middle digit positions, the expectation of the product of bounded mean-zero single-digit functions at those positions is \(O_{b,s,A,\lambda}(n^{-A})\) for every fixed \(A\). The functions have sup norm at most one; their means refer to a uniform digit. The positions are \(r+m,\ldots,r+K-1\). With no digit function, the total log-prime mass is \(H/\varphi(q_0)(1+O_A(n^{-A}))\).

For the mass, and whenever the highest tested position \(j\le n/5\), use Thorner–Zaman (3.2) with the fixed radical of \(Lb\) (one of finitely many possible values), interval length \(H\), and modulus \(Lb^{j+1}\) or \(q_0\). The required inequality \(H/\varphi(q)\ge x^{7/12+\varepsilon}\) holds for a fixed positive \(\varepsilon\), where \(x\asymp X_0\) is the upper endpoint of \(I\). The fixed-radical remark preceding (3.2) rules out an exceptional zero for all sufficiently large such moduli; here \(q\ge b^m\to\infty\). The displayed relative error in (3.2) is \(O_A(n^{-A})\), since \(\log(qx/H)=O(n)\). All extensions of the low block are reduced and have the same main weight. Summing with the centered digit functions cancels the main weight exactly. [Thorner–Zaman, §3.1, equation (3.2)](https://arxiv.org/pdf/2108.10878)

For \(j>n/5\), expand each digit function in additive characters on the cyclic group of order \(b^{j'+1}\) for its own position \(j'\). The function is constant on \(b\) consecutive intervals of length \(b^{j'}\). The normalized Fourier coefficients of each interval have absolute values bounded by \(\min(1,1/[2\min(t,Q-t)])\) at nonzero frequency \(t\bmod Q\), \(Q=b^{j'+1}\), by the geometric-sum formula. The Fourier \(\ell^1\) norm is \(O_b(n)\). The highest digit function has zero coefficients at all multiples of \(b\): at frequency \(bk\), the translates between digit blocks have phase \(e(k)=1\) and the digit values sum to zero. The progression indicator modulo \(q_0\) has normalized Fourier \(\ell^1\) norm 1.

On the common denominator \(Lb^{j+1}\), every frequency in the product has numerator \(Lt\) plus a multiple of \(b\), with \(b\nmid t\) and \((b,L)=1\). For some \(p\mid b\) the numerator has valuation \(<v_p(b)\), so the reduced denominator \(q\) is at least \(p^{jv_p(b)}\ge b^{\kappa j}\). It is at most \(Lb^{j+1}\le X_0^{1-\lambda+o(1)}\). In base 2 with \(L=1\) the denominator is exactly \(2^{j+1}\). At a reduced rational frequency \(a/q\), the Montgomery–Vaughan estimate
\[
 \left|\sum_{k\le Y}\Lambda(k)e(ak/q)\right|
 \ll(Yq^{-1/2}+Y^{4/5}+\sqrt{Yq})(\log(2Y))^{5/2}
\]
holds. Difference the sums at the two endpoints of \(I\), discard prime powers at cost \(O(\sqrt{X_0}\log^2 X_0)\) per frequency, and multiply by the Fourier norm \(O_{b,s}(n^s)\). Before conditioning this gives \(X_0^{1-\lambda/2+o(1)}\); the per-class mass is \(H/\varphi(q_0)\ge X_0^{1-\alpha-o(1)}\). The resulting power saving proves the estimate. [Montgomery–Vaughan, Theorem 17.1, (17.29)](https://personal.science.psu.edu/rcv4/571s25/montgomery-vaughanII.pdf#page=77)

**Functional consequence.** Given the full low prefix, linearly interpolate the middle partial sums divided by \(\sigma\sqrt{K-m}\) on \([0,1]\). Their law converges to standard Brownian motion, uniformly in the chosen prefix, prescribed high word and extra residue. For finite-dimensional distributions use moments: every monomial in a fixed number of digit scores splits by positions; at each distinct position subtract from its power its fair mean. All terms with a centered factor are \(O_A(n^{-A})\), after expanding the other factors into means and centered functions. In a fixed-degree moment of sums there are only polynomially many monomials. The fair normalized moments therefore transfer and the Gaussian law is moment determinate. For any interval of \(\ell\ge1\) middle steps, its fourth moment is \(\ll_b\ell^2+\ell^4 O_A(n^{-A})\ll_b\ell^2\); the same argument gives the \(2k\)-th moment \(O_{b,k}(\ell^k)\). Interpolation yields the usual fourth-moment tightness criterion. On time gaps below one mesh width the slope bound gives the same squared time-gap estimate, also across an adjacent mesh boundary. Uniformity follows by applying the proof to an arbitrary sequence of choices.

In particular the prime and fair middle paths can be coupled to differ by \(o(1)\) in scaled supremum norm with probability \(1-o(1)\), uniformly in the prefix: both laws converge to Brownian motion in the Prokhorov metric. The Brownian minimum and terminal height each have a continuous distribution; the probabilities of intervals of width \(o(1)\) for either tend uniformly to zero. Thus their barrier and terminal-threshold tests agree to \(o(1)\), uniformly in both thresholds, including thresholds depending on the deterministic prefix. This comparison also holds with a bounded 1-Lipschitz test on the joined path, because joining the same deterministic initial segment and extending by a constant is Lipschitz in the middle path. All limits at this step keep \(\lambda\) fixed.

## Retaining the barrier probability

Average the middle comparison only over the first \(m\) free words that survive from \(h\). Their masses, conditional on the original cylinder, are \(b^{-m}(1+O_A(n^{-A}))\), uniformly; summing the mass formula for the refined cylinder gives the denominator. The sum of the comparison errors is \(o_\lambda(P_m(h))=o_\lambda(P_N(h))\). In particular all comparisons of survival through \(K\), location at \(K\), and bounded Lipschitz tests on this truncated path have this additive precision. The constant in \(P_m(h)/P_N(h)\ll_b \alpha^{-1/2}\) is independent of \(h\). This averaging step is why an ordinary global invariance principle alone would give insufficient precision.

Take \(R=\lceil\sqrt{12\lambda N\log(1/\lambda)}\rceil\). Among the \(b^{N-K}\) free high blocks above \(K\), the proportion with a partial sum of absolute value \(>R\) is at most \(2\exp(-R^2/[2(N-K)])\ll\lambda^5\) for each fixed small \(\lambda\) as \(N\to\infty\), by the exponential martingale maximal inequality for bounded symmetric steps. Bounds for primes must allow dependence between these blocks and the low prefix. For each bad high block and each surviving word of length \(m\), prime candidates lie in an interval of length \(b^{r+K}\) and one reduced class modulo \(Lb^{r+m}\). Brun–Titchmarsh gives
\[
 \#p \ll_b \frac{b^{r+K}}{n\varphi(Lb^{r+m})}.
\]
Indeed \(\log(b^{r+K}/(Lb^{r+m}))\asymp_b n\) with an absolute lower ratio for the indicated small \(\lambda\). Multiplying by the two numbers of words and dividing by the original cylinder mass bounds this exceptional probability by \(O_b(\lambda^5P_m(h))\), or \(O_b(\lambda^5\alpha^{-1/2}P_N(h))\). The same bound with no sieve holds for the fair model by independence. [Montgomery–Vaughan, *The large sieve*](https://doi.org/10.1112/S0025579300004708)

Off that exceptional set, survival and exceeding \(D\) at the final free digit can differ from their truncated tests only when the surviving height at \(K\) lies within \(R+1\) of zero or \(D\). By (4) and the transfer at \(K\), this costs at most
\[
 O_b\big(P_N(h)(R+1)/\sqrt N\big)+o_\lambda(P_N(h))
\]
in both models. Therefore their probabilities differ by \(o(P_N(h))\) after letting \(N\to\infty\) and then \(\lambda\downarrow0\). The fixed high word survives precisely when its starting height is at least \(D\). Formula (3) proves (1).

The very same estimates for a bounded 1-Lipschitz path test on the free part show, after dividing by \(P_N(h)\), that its expectation conditional on free survival differs by \(o(1)\) between prime and fair models. On the good set, replacing the whole final portion by its height at \(K\) changes the normalized path by at most \(R/(\sigma\sqrt N)\), while the probability of survival to \(K\) is \(O_b(P_N(h))\). This remains valid with a terminal threshold in addition to the test, with error measured on the free-survival scale. Paths may be represented as increments from their starting height or with their deterministic initial height added in both laws.

## All real cutoffs and the limiting paths

For each admissible units digit use \(r=1\). Its initial height is 1 after a plus, zero after a stay; a minus fails immediately. Write \(n=\lceil\log_b X\rceil\) and \(s=\lceil 5\log_b(n+1)\rceil\). Partition \([0,X]\) into complete aligned intervals of length \(b^{n-s}\), and a terminal remainder. Omit the very first interval and that remainder. Any complete retained interval has a nonzero leading word with at most \(s\) digits (use its true bit or digit length). Its free length is \(n+O(s+r)\); the required high deficit is at most \(s\). From (3) and the lattice local central limit theorem, its surplus threshold changes the survival probability by a relative \(o(1)\) when \(h\) is fixed. More generally the same holds for any \(h\ge0\), by (4) with \(D\le s\). Each omitted interval contains at most \(O(b^{n-s}/(Lb^r)+1)\) eligible integers per class, negligible against a prime count of size \(X/[\varphi(Lb^r)n^{3/2}]\). These bounds apply to growing \(r+\log L=o(n)\) too. Uniformity of the preceding estimates allows all the retained intervals to be summed, and \(n_{\rm interval}\log b=\log X+O_b(s)\). The prime fractions of units digits in the extra reduced class tend to \(1/\varphi(b)\), by the same mass estimate. This proves (2). In binary the sole reduced digit is a plus and \(\sigma=1\).

A separated upper word with \(d=o(\sqrt n)\) has \(D=o(\sqrt n)\) and changes a fixed-height survival probability by a relative \(o(1)\). This also gives the same relative count uniformly on any interval inside a single \(n\)-digit range whose length is \(b^{n-o(\sqrt n)}\). To see this, choose aligned pieces of length \(b^{\lfloor\log_b H\rfloor-s}\), with \(s=\lceil5\log_b(n+1)\rceil\), when the interval length is \(H\). There are at most two partial pieces, and \(O(H b^{-s})\) discarded integers before restricting the residue. All retained pieces have \(o(\sqrt n)\) prescribed high digits.

For a zero-height fair symmetric walk conditioned to remain nonnegative up to time \(N\), the linearly interpolated path on the \(\sigma\sqrt N\) scale converges to the standard Brownian meander. For simple walks, prepending a positive step changes weak nonnegativity into strict positivity and has vanishing rescaled effect. The lazy version also follows by the independent binomial clock counting nonzero steps; on fixing that clock's endpoint \(t\), its weight under survival is proportional to \(P_t^{\rm simple}(h)\), so its exponential concentration is preserved and its rescaled time change converges uniformly to the identity. For fixed starting height the same limit follows from the Markov property. In the simple walk the normalized, unconditioned surviving path measures at \(h-1\) and \(h+1\) sum to twice the one at \(h\) after the negligible first time step; at zero the lower branch is killed. Induction gives \((h+1)\) times the height-zero limiting measure on the \(\sqrt N\)-multiplied scale. [Iglehart](https://doi.org/10.1214/aop/1176996607) · [Bolthausen](https://doi.org/10.1214/aop/1176996098)

Apply the path comparison for free survival in each retained interval. Appending at most \(s\) deterministic digits, and prepending the units digit, changes scaled heights by \(o(1)\); the linear time change tends uniformly to the identity and the path laws are tight. Full survival differs from free survival by a relative \(o(1)\) here. The mixture over intervals gives the asserted meander on \([0,1]\). One can use the true expansion length of the selected prime, or stop at that length on the common time scale \(\log_b X\).

**All endpoint moments.** In the binary case, if \(p\) is uniform among ballot primes through \(X\) and \(n=\lceil\log_2 X\rceil\), then
\[
 \mathbb E\,s_2(p)=\frac n2+\sqrt{\pi/8}\sqrt n+o(\sqrt n),\qquad
 \operatorname{Var}(s_2(p))=\frac{4-\pi}{8}n+o(n).
\]
Here is the integrability detail. Fix one sufficiently small \(\lambda>0\). For a bounded fixed starting height \(h\), a surviving fair \(m\)-step prefix can hit \(T\sqrt N\) only if it hits \(\lfloor T\sqrt N/2\rfloor\) before \(-1\), and then climbs the remaining distance within \(m\) steps. Gambler's ruin and the maximal Hoeffding bound give probability \(\ll_h (T\sqrt N)^{-1}e^{-cT^2}\) for \(T\ge1\). This also bounds the low-prefix prime probability by the uniform class mass estimate. For the middle portion, the transferred \(2k\)-th increment moments imply a \(2k\)-th maximum moment \(O_{b,k}(N^k)\) for any \(k>1\), uniformly conditional on a prefix. To verify the maximal estimate, partition a dyadic completion of the time set at level \(i\) into at most \(2^i\) blocks of size \(O(N/2^i)\), padding with deterministic zero increments. Bound the maximum block sum in \(L^{2k}\) by the \(2k\)-root of the sum of its block moments. Summing the resulting \(O(\sqrt N\,2^{-i(k-1)/(2k)})\) over levels bounds the maximum of all initial sums. Only the \(O(N^{-1/2})\) mass of surviving low prefixes contributes. The high free block, together with a surviving low prefix, has absolute-maximum tail \(O_b(N^{-1/2}e^{-cT^2})\) above \(T\sqrt N\) by the same sieve and high-word count. This gives bounded conditional moments of the scaled maximum of every fixed order. The first and last partial intervals in the all-\(X\) decomposition can be bounded for a specified moment order by taking \(s=C_k\log_b(n+1)\) with \(C_k\) sufficiently large, since every path has maximum at most \(n\). The length differs from \(n\) by \(O(\log n)\) in the surviving complete blocks, with the same negligible exceptions. These estimates give uniform integrability of each endpoint power. The Rayleigh moments are therefore the limits, including \(\mathbb E M_1=\sqrt{\pi/2}\) and \(\operatorname{Var} M_1=(4-\pi)/2\); the identity \(2s_2(p)=\text{length}(p)+\text{final height}(p)\) gives the displayed formulas.

## A second scale at the low bits

Return to binary digits. Let \(r=o(n)\) with \(r\ge1\). For an \(r\)-bit word \(a\) whose LSB-first walk stays nonnegative and ends at \(h\), set
\[
 \nu_r(a)=2^{-r}(h+1);
\]
give other words mass zero. These are consistent probability distributions. At height \(h\), the next step under this law is up with probability \((h+2)/(2(h+1))\) and down with probability \(h/(2(h+1))\). This is the simple walk conditioned to stay nonnegative forever (its Doob transform). Under its law \(Y_i=1+h_i\) satisfies \(\mathbb E(Y_{i+1}^2\mid Y_i)=Y_i^2+3\), so \(\mathbb E Y_r^2=1+3r\) and \(\Pr(\max_{i\le r}Y_i>t)\le(1+3r)/t^2\).

**Total variation.** The law of the bottom \(r\) bits of a uniform ballot prime through \(X\) has total variation distance \(o(1)\) from \(\nu_r\), uniformly also in the permitted extra odd class. To prove this, use (1) with this low word in the all-\(X\) decomposition. Each retained high word has length \(O(\log n)\). By (4) its deficit costs a relative \(O((1+\log n)/\sqrt n)\) against \(P_N(h)\). The resulting mass for \(a\), divided by the total mass for all ballot primes, is
\[
 (1+o(1))\frac{2^{-r}P_{n-r}(h)}{P_n(0)}.
\]
Replacement of \(P_N(h)\) by \(P_{n-r}(h)\) when the two times differ by \(O(\log n)\) follows uniformly from (3): couple by the extra \(O(\log n)\) steps and apply (4) at the earlier time to heights within \(O(\log n)\) of the boundary. All sufficiently large ballot primes start with 1. The factor of two for odd primes cancels in this ratio. For \(h=o(\sqrt n)\) the ratio to \(\nu_r(a)\) tends uniformly to 1. For all \(h\) it is bounded by an absolute constant using \(P_{n-r}(h)\ll(h+1)/\sqrt n\). The estimate on \(\mathbb E Y_r^2\) lets us discard, under \(\nu_r\), all but \(h=o(\sqrt n)\) with vanishing probability, proving the claim. In particular every other permitted odd arithmetic progression has the same 2-adic limit.

**Two limiting processes.** When \(r\to\infty\) and \(r/n\to0\), the path of the low \(r\) digits on its own \(\sqrt r\) scale tends to a three-dimensional Bessel process started at zero. Jointly the full \(\sqrt n\)-scale path tends to an independent standard Brownian meander. For the small-scale marginal apply total variation and the invariance principle for the walk conditioned to stay nonnegative forever. For joint independence we also need the meander uniformly when the free walk starts from any \(h=o(\sqrt N)\). For the simple walk, Caravenna–Chaumont Theorem 1.1 gives convergence of the rescaled eternal Doob transform started at that height to the Bessel process started at zero. Undo the transform on the first \(N\) steps: the fair killed measure equals the eternal path measure multiplied by \((h+1)/Y_N\). The variables \(\sqrt N/Y_N\) are uniformly integrable under these eternal measures. Indeed their expectation on \(Y_N<\varepsilon\sqrt N\) is
\[
 \frac{\sqrt N}{h+1}\Pr_h(B_N,\,1+h+S_N<\varepsilon\sqrt N)
 \ll \varepsilon+N^{-1/2}
\]
by (4). Truncate the reciprocal at zero, pass to the Bessel limit, and normalize. The resulting limit is the same as for starting height zero, hence the finite-horizon meander just identified. [Caravenna–Chaumont, Theorem 1.1](https://arxiv.org/abs/math/0602306)

Finally, under \(\nu_r\) all but \(o(1)\) of the low words have \(\max Y_i=o(\sqrt n)\), by the maximal inequality above. For any sequence of these typical prefixes, the full prime path conditional on that exact prefix and success converges to the same meander: use the free path comparison, the preceding starting-height result, and the negligible amplitude and time length of the initial segment. This convergence is uniform on a typical set, e.g. choose the amplitude cutoff \((n(1+r))^{1/4}\). Conditional expectation then gives independence against any bounded test of the low path. The same argument iterates over any fixed number of successively separated mesoscopic scales, using the Markov property and the same eternal-transform invariance principle between successive scales.

## Checks and boundaries

The file [BallotPrimePaths.lean](BallotPrimePaths.lean) checks the source digit convention, the concatenation criterion, membership in the complete finite family of surviving paths, the reflection count with arbitrary starting height and endpoint cutoff, the central binomial total, even-mode Fourier cancellation, and the binary conductor lower bound with an odd additional modulus. It was checked with the project's pinned Lean 4.33.1 and Mathlib. The printed dependencies are the standard axioms \(\mathrm{propext}\), classical choice and quotient soundness. The prime estimates, probabilistic invariance principles and their combination above are mathematical proofs in prose. [Kernel transcript](lean-check.log)

Two independent segmented sieves and opposite-direction digit checks counted **1,100,595,411 out of 4,118,054,813 primes** through \(10^{11}\). Through \(10^{10}\), the counts are **125,218,461 out of 455,052,511**. All 47 prime-count and joint bit-length/endpoint histograms agree byte-for-byte, SHA-256 \(\texttt{7c3b310c0caee7909586073a291b99b18e1917ec989d107943be2954df42be25}\). The computational desk coordinator ran these on Gaston and Beauty. [Census and reproduction instructions](census/README.md)

## Ordered counts of all digit labels

For any radix the ordered-count variant has a sharp prime asymptotic, a growing initial block described by the Schur–Weyl law, and independent local Dyson and macroscopic chamber-meander limits. [Proof and finite checks](ordered-digit-counts.md)

## Decimal wedges of arbitrary slope

Every real logarithmic exponent above one half occurs for a decimal suffix rule. Every positive rational slope except one yields a transcendental exponent and prime counts by length with no polynomial recurrence. [Proof, process laws and independent census](decimal-wedges.md)
