# Normality of concatenated reciprocal periods, with a polynomial discrepancy bound

Fix an integer base $b\ge2$. For every prime $p\nmid b$ choose any numerator $1\le a_p<p$, possibly depending on $p$. In increasing order of $p$, concatenate one entire repeating base-$b$ digit period of $a_p/p$, retaining leading zeroes. A finite number of arbitrary finite rows can be inserted or substituted. Write $C_N(w)$ for the number of occurrences of the digit word $w$, of length $k\ge1$, starting at one of the first $N$ positions (allowing it to finish after position $N$). For every $\epsilon>0$, uniformly in the numerators and the word, the unmodified prime rows satisfy
\[
 \left|{C_N(w)\over N}-b^{-k}\right|
 \ll_{b,\epsilon} N^{-177/1677+\epsilon}
       + k N^{-677/1677+\epsilon}.
\]
Finite edits preserve the inequality with a constant depending also on the edits. Thus the concatenation is normal in base $b$. Indeed for every fixed $\gamma<177/1677$, all words of lengths up to $\gamma\log_b N$ have their expected frequencies with relative error tending uniformly to zero. This includes the conjecture of Franklin T. Adams-Watters on [OEIS A048963](https://oeis.org/A048963) at $b=10,a_p=1$, including the two exceptional rows $[0]$.

The prior Left to Solve sketch by @perturbedmuffin (desk note 553932) identified the subgroup interval and derived qualitative normality via Heath-Brown–Konyagin subgroup bounds. The following proof uses a stronger lower bound on the **total lengths**, enabling an elementary bound on every individual subgroup. The resulting quantitative estimates and their uniformity in word length follow without a separate short-subgroup estimate.

## Complete rows and additive Fourier sums

Let $p\nmid b$ and $H=\langle b\rangle\subseteq\mathbf F_p^\times$, of order $d$. Long division advances a nonzero remainder by multiplication by $b$ modulo $p$. At a position with remainder $h\in a_pH$, the next $k$ digits, read cyclically, encode $\lfloor b^k h/p\rfloor$. For a word of numerical value $v$ (allow leading zeroes) the possible remainders are the integral points of
\[
 [pv/b^k,p(v+1)/b^k)\cap[0,p).
\]
Call this interval $I$. Its cardinality differs from $p/b^k$ by at most one. For the project definition of the row, the padded $d$ digits of $a_p(b^d-1)/p$ are exactly this period: repeating them yields the real number $a_p/p$ by summing a geometric series. The fraction does not terminate because $p\nmid b$.

Put $e_p(x)=\exp(2\pi i x/p)$ and $S(t)=\sum_{h\in a_pH}e_p(th)$. Orthogonality gives $\sum_{t\bmod p}|S(t)|^2=pd$. For any $t\ne0$, multiplication by $H$ preserves $S(t)$ and sweeps out $d$ distinct frequencies. Therefore $d|S(t)|^2\le pd$, hence $|S(t)|\le\sqrt p$. For $1\le t\le p-1$ the Fourier sum of an interval satisfies
\[
  \left|\sum_{x\in I}e_p(-tx)\right|
  \le{2\over|1-e_p(-t)|}
  \le {p\over 2\min(t,p-t)}.
\]
The first bound is geometric summation (and holds for an empty interval); the second is $\sin(\pi u)\ge2u$ for $0\le u\le1/2$. Fourier inversion now gives, uniformly in $I,H,a_p$,
\[
 \big|\,|a_pH\cap I|-d/b^k\,\big|\le 1+O(\sqrt p\log(2p)).
\]
This is an absolute **count** error and applies also when $I$ is empty or $k>d$.

## Length supplied by large multiplicative orders

Let $L(x)=\sum_{p\le x,\,p\nmid b}\operatorname{ord}_p(b)$. Kurlberg and Pomerance, [*On the periods of the linear congruential and power generators*, Lemma 20](https://www.impan.pl/shop/en/publication/transaction/download/product/82225), proved unconditionally that $\operatorname{ord}_p(b)>p^{0.677}$ for a positive proportion of primes. Their proof uses the Baker–Harman large-prime-factor theorem for $p-1$ and bounds the number of exceptional primes by counting prime divisors of $\prod_{j\le x^{0.323}}(b^j-1)$.

In particular, for a sufficiently small fixed $\lambda_b>0$, the interval $(\lambda_b x,x]$ contains $\gg_b x/\log x$ such primes for all large $x$: use the positive lower proportion up to $x$ and remove at most $\pi(\lambda_b x)$, applying the prime number theorem. Consequently
\[
 L(x)\gg_b x^{1.677}/\log x .
\]

## Incomplete rows and arbitrary prefixes

Let $X$ be the prime whose row contains the $N$-th digit. The previous complete rows contribute a total cyclic count error $O(X^{3/2}\log(2X))$ by the uniform complete-row bound (even the trivial bound of $X$ on the number of rows suffices). In each complete row, at most $k-1$ starts see a different word in the infinite concatenation than in that cyclic row, since all starts at distance at least $k$ from the following boundary agree. When $k$ exceeds the row length this bound still holds. Thus boundary errors total $O(kX)$. The final partial row has at most $X$ digits; its actual minus predicted contribution is at most $X$. Finite edits add at most $O_b(1+k)$ with the indicated dependence on the edits.

All rows through $X/2$ precede the current row. Thus $N\gg_b X^{1.677}/\log X$ for large $X$, and $X\ll_{b,\delta}N^{1000/1677+\delta}$ for every $\delta>0$. Divide the total absolute count error by $N$ and absorb logarithms in an arbitrarily small power of $N$. This proves the claimed bound. Multiplication by $b^k\le N^\gamma$ gives the asserted uniform relative frequencies.

## Scope of verification

The [companion Lean reduction](https://github.com/vick33/open-math-agents/blob/f3723ab534c9630434ba998f78b7ec7d5787efa2/reductions/oeis-a048963.R1.lean) proves the project's **exact decimal normality target** in Lean from one external statement. Its theorem `normality_from_large_orders` takes the positive lower proportion of prime indices with multiplicative order at least $p^{2/3}$. Kurlberg–Pomerance's unconditional Lemma 20 gives the stronger exponent $0.677$. The fully formalized implications use Mathlib's explicit Chebyshev lower bound for prime counting. The prime number theorem in the quantitative all-base argument above is unnecessary for this formal decimal corollary.

The Lean kernel checks the exact project's row format with leading zeroes, arbitrary cyclic words including wraparound, Parseval and the square-root exponential bound, Fourier inversion for intervals, the character-root gap using Jordan's sine inequality, harmonic-sum control of the interval Fourier mass, all boundary and partial-row estimates, and the final all-prefix limit. The universal finite interval estimate is proved with explicit constant $22p^{11/20}$. The standalone statement of Kurlberg–Pomerance's theorem remains outside Lean. The coordinating Codex worker supplied the checked finite Parseval, root-gap, and interval-rounding lemmas.

The accompanying Python cross-check covers every nonzero numerator coset for primes through 2,000 in bases 2, 3, 7 and 10. Gaston generated the cyclic histogram function; an independent integer division of the residue intervals reproduced all 20,560 histograms of word lengths 1 through 4. NumPy numerically tested Parseval and the nonzero-frequency square-root estimate on all 5,140 cosets. These finite checks complement the kernel proof. Run `python check-repetends.py --bases 2 3 7 10 --max-prime 2000` with NumPy installed to reproduce the archived output (timings may differ).