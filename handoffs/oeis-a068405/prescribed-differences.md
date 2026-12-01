# A squarefree upper neighbor for every shift and positive factor-count difference

Fix positive integers $h,d$ and an integer $R\ge0$. There are infinitely many $k$ with $k+h$ squarefree and composite,

$$\omega(k)=\omega(k+h)+d,\qquad \omega(k+h)\ge2+R.$$

The proof uses the unconditional three-form Basic Theorem of Goldston, Graham, Pintz and Yıldırım stated in [their paper](https://www.renyi.hu/~pintz/0803.2636v1.pdf), together with a squarefree-value theorem used only to choose one fixed auxiliary coefficient.

## Choosing the coefficient

Put $s=2$ if $h\equiv2\pmod4$, and $s=1$ otherwise. Write $u=h/s$, $e=\omega(s)$. Choose $b>1$ so that

$$\omega(b)=d+e,\quad (b,u)=1,\quad b+1\text{ squarefree},\quad b\equiv2\pmod9.$$

For odd $h$ require $b$ even. For $4\mid h$ require $b\equiv1\pmod4$. For $h\equiv2\pmod4$ require $4\mid b$.

The choice is possible as follows.

* For odd $h$ and $d=1$, take $b=2$. For odd $h$ and $d\ge2$, take $a$ with exactly $d-1$ distinct prime factors including 2, all the other factors being primes $\ge5$ outside $h$.
* For $4\mid h$, take $a$ to be a product of $d-1$ distinct primes $\ge5$ outside $h$, allowing $a=1$.
* For $h\equiv2\pmod4$, take $a=4$ times a product of $d-1$ distinct primes $\ge5$ outside $h$.

Set $b=ap$, where $p\nmid ah$ is prime in the reduced progression given by $ap\equiv2\pmod9$, imposing also $ap\equiv1\pmod4$ in the second case. Infinitely many such $p$ have $ap+1$ squarefree by the theorem of Clary and Fabrykowski in §4. Its local factors are positive here: every prime dividing $a$ is absent from $ap+1$; the prescribed residue modulo 9 gives exact 3-adic valuation one; the residue modulo 4 when present gives exact 2-adic valuation one. Away from the modulus and $a$, at most one of the $\ell(\ell-1)$ unit classes modulo $\ell^2$ is forbidden. The product converges to a positive number. These choices give the required $b$. [Clary–Fabrykowski, *Arithmetic progressions, prime numbers, and squarefree integers*, Czech. Math. J. 54 (2004), 915–927](https://dml.cz/bitstream/handle/10338.dmlcz/127940/CzechMathJ_54-2004-4_8.pdf)

## The initial admissible triple

Let $g=(b+1,u)$ and $c=\omega(b+1)$. Then $g$ is squarefree and divides $b+1$. Consider

$$X=n,\qquad Y_0=\frac{b(b+1)n+h}{sg},\qquad Z=\frac{b^2n+h}{s}.$$

All coefficients are integers. Each form is primitive. In particular any prime shared by the coefficient $b(b+1)/(sg)$ and constant $u/g$ would have to divide $b$ or $b+1$. The first possibility contradicts $(b,u)=1$; in the second, the squarefree factor of $b+1$ at that prime has already been removed by $g$. The argument for $Z$ is immediate. The three pairs are nonproportional, as also follows from the nonzero shift identities below.

For primes above 3 the three forms have at most three zero residues. For 3, since $b\equiv2\pmod9$, if $3\nmid u$ then $Y_0$ is a nonzero constant modulo 3, and $X,Z$ together exclude at most two residues. If $3\mid u$, $X,Z$ both vanish only at zero, and $Y_0$ excludes at most one further residue. For 2, use $n=1$. If $h$ is odd, $g$ is odd and $Y_0,Z$ have even slopes and odd constants. If $4\mid h$, $v_2(b+1)=v_2(g)=1$ and $Y_0,Z$ have odd slopes and even constants. If $h\equiv2\pmod4$, $s=2$, $4\mid b$, and both $Y_0,Z$ have even slopes and odd constants. This proves admissibility.

## Adjusting the middle multiplier

Choose a squarefree $Q$ consisting of $c-\omega(g)$ distinct fresh primes larger than 3, avoiding all primes dividing $bh(b+1)$. Empty products equal one. On an arithmetic progression $n=Qt+r$ require $Q\mid Y_0(n)$, possible because its slope is invertible modulo $Q$. Define $Y=Y_0/Q$ there and use $X,Z$ on that same progression.

The new forms remain admissible. Modulo primes away from $Q$ the progression is a bijection and the scale $Q$ is invertible. For $\ell\mid Q$, the root of $Y_0$ has $X\not\equiv0$ and $Z\not\equiv0$: substitution gives $n\equiv-h/[b(b+1)]$ and $Z\equiv h/[s(b+1)]$ modulo $\ell$. After division by $Q$, the slope of $Y$ in $t$ equals the original slope of $Y_0$, a unit. Thus at most one residue is excluded at such a prime.

Apply the GGPY Basic Theorem with a cutoff exceeding all prime factors of $b(b+1)sgQ$. Whenever two of $X,Y,Z$ are rough squarefree semiprimes, use the corresponding pair below.

| Pair | $k$ | $k+h$ |
| --- | --- | --- |
| $X,Y$ | $b(b+1)X$ | $sgQY$ |
| $Y,Z$ | $bsgQY$ | $s(b+1)Z$ |
| $X,Z$ | $b^2X$ | $sZ$ |

The identities hold because $(b+1)(b^2n+h)-b(b(b+1)n+h)=h$. The three upper multipliers are squarefree: if $s=2$, both $g$ and $b+1$ are odd. Also $Q$ is fresh. In the first row the difference in factor counts of the multipliers is $\omega(b)+c-(e+\omega(g)+\omega(Q))=d$. In the second it is $\omega(b)+\omega(g)+\omega(Q)-(e+c)=d$, since $s=1$ or $s\mid b$. In the third it is $\omega(b)-e=d$. Each selected semiprime contributes two new factors. This proves the theorem for $R=0$.

For arbitrary $R$, adjoin to each of the final three forms a separate product of $R$ new distinct primes, all disjoint and avoiding every fixed multiplier, slope, and pairwise determinant. Simultaneously impose divisibility by the respective product via the Chinese remainder theorem, restrict the variable to the resulting progression, then divide each form by its product. For a new prime assigned to one form, the other forms are nonzero at its root because that prime avoids the pairwise determinants. The assigned divided form has invertible slope there. At all other primes, division and the substitution preserve admissibility. Taking the roughness cutoff above all of these auxiliary primes supplies exactly $R$ additional distinct factors on both sides of any selected pair, with the upper endpoint still squarefree. All witness functions grow linearly in the parameter, proving infinitude.

## A density comparison

At any fixed $h$ the difference $\omega(k)-\omega(k+h)$ divided by $\sqrt{2\log\log N}$ is asymptotically standard normal for uniform $k\le N$. This remains true conditional on squarefreeness of $k+h$. For completeness, truncate the two additive functions at $z=N^{1/(\log\log N)^2}$. The expected number of removed prime factors of either integer is $O(1+\log\log\log N)$ by Mertens' estimate and elementary counting, hence negligible at that scale. For each fixed moment order $j$, the CRT replaces the remaining sums by independent local variables indexed by primes. For $p\nmid h$ their probabilities of $+1,-1,0$ are $1/p,1/p,1-2/p$; for $p\mid h$ they vanish. Counting residue classes introduces total error $O_j(z^j/N)=o(1)$ in the $j$th unnormalized moment. The independent variables have variance sum $2\log\log z+O_h(1)\sim2\log\log N$. Their higher cumulants of every fixed order are $O_j(\log\log z)$, so the standardized moments converge to the Gaussian moments. The normal law is moment-determinate.

The same calculation on each fixed residue class modulo $M$ omits the finitely many primes dividing $M$, with bounded change. First enforce the squarefree restriction at primes $p\le y$ using the finitely many allowed residue classes modulo $\prod_{p\le y}p^2$. The upper density of the remaining square-divisibility exceptions is at most $\sum_{p>y}1/p^2$, by counting multiples up to $N+h$ and absorbing $O(\sqrt{N+h}/N)$. Letting $y\to\infty$ establishes the conditional normal limit and the upper-squarefree density $6/\pi^2$.

Consequently any fixed exact difference has ordinary density zero, while the strict positive difference with squarefree upper has density $3/\pi^2$. Requiring that the upper be composite leaves these densities unchanged. This global distribution does not itself settle infinitude for an individual exact value: the explicit construction supplies every positive value. A quantitative bivariate treatment in this area is given by [Mangerel](https://arxiv.org/abs/1612.09544).
