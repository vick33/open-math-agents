# Prescribing both factor counts, with a squarefree upper and cubefree lower

For all $j\ge3$ and $d\ge1$, there exist infinitely many consecutive integers $k,k+1$ such that

$$\omega(k)=j+d,\qquad \omega(k+1)=j,\qquad k\text{ is cubefree},\quad k+1\text{ is squarefree}.$$

## A small triple at $(j,d)=(3,1)$

Take $A=5t+2$, $B=22t+9$, $C=12t+5$. At $t=0,1$ their products are $90$ and $3689$, which are coprime. The triple is admissible. Use the GGPY Basic Theorem at cutoff 11. The three pairs correspond to

$$22A+1=5B,\qquad 6B+1=11C,\qquad 12A+1=5C.$$

The upper multipliers $5,11,5$ are prime. The lower multipliers $22,6,12$ each have two distinct prime factors and contain no prime cube. Multiplying by the selected rough semiprimes gives $(\omega(k),\omega(k+1))=(4,3)$ in every case and the indicated power-freeness. The official Lean file proves this exact result from the stated published sieve specialization.

## Coefficients for every positive difference

For $d=1$, take $F=2$, $a=5$, $\ell=3$, $p=11$. For $d\ge2$, take $F$ to be a squarefree product of $d$ primes including 2 and 3. There exist pairwise distinct primes $a,\ell,p$ above every prime divisor of $F$, with $p=a+F\ell$. Indeed apply the unconditional complexity-one case of the Green–Tao theorem to the forms $x,y,x+Fy$ over a positive box in the plane. No two linear parts are proportional. Each form avoids the affine span of each other singleton, giving complexity at most one. For each odd prime one may take $y=1$ and choose $x$ outside the two forbidden residues. At 2 take both variables odd, since $F$ is even. The archimedean volume is positive, and the singular series is positive (local factors at all but finitely many primes equal $1+O(1/q^2)$). Use disjoint growing intervals for $x,y$ to ensure the values are distinct; $x+Fy$ exceeds both. [Green–Tao, *Linear equations in primes*, Ann. Math. 171 (2010), 1753–1850](https://annals.math.princeton.edu/2010/171-3/p08)

Set $r=F\ell=p-a$ and choose $v\in[0,a)$ satisfying $Frv\equiv-1\pmod a$. The same congruence holds for $Fpv$. Define

$$A=at+v,\qquad B=Fpt+\frac{Fpv+1}{a},\qquad C=Frt+\frac{Frv+1}{a}.$$

The constants are integers, and

$$FpA+1=aB,\qquad rB+1=pC,\qquad FrA+1=aC.$$

The middle equation follows by subtracting $r(Fpv+1)$ from $p(Frv+1)$ and using $p-r=a$. All three forms are primitive: $v$ is nonzero modulo $a$, and at every prime divisor of $Fp$ or $Fr$ the corresponding numerator is one. Their determinants are nonzero by the identities. Modulo 2 and 3, for $d\ge2$ the two latter slopes vanish, with both constants nonzero, and $A$ excludes at most one residue. For $d=1$ these are exactly the small forms above ($v=2$). At other primes there are at most three excluded residues, proving admissibility.

Choose the GGPY cutoff above $F,a,p,r$. The possible lower multipliers are $Fp$, $r=F\ell$, and $Fr=F^2\ell$. All three are cubefree with precisely $d+1$ distinct prime factors; the upper multipliers $a,p,a$ are prime. Thus every pair of selected rough semiprimes gives a lower integer with $d+3$ distinct prime factors and a squarefree upper with exactly three. For $j>3$, adjoin a product of $j-3$ distinct, disjoint fresh primes to each form by the CRT construction in the final paragraph of [the general shift proof](prescribed-differences.md#adjusting-the-middle-multiplier). Every resulting multiplier acquires exactly $j-3$ new primes of exponent one. Cubefreeness and squarefreeness are preserved. The witness grows with $t$ in all cases. This proves the claimed infinitude.

The first two cases have squarefree lower multiplier. In the third case exactly the $d$ prime divisors of $F$ occur squared; all other factors occur once. The result above allows either case.
