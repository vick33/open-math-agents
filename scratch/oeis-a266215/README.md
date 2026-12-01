# A rational Hasse obstruction in the fibers of OEIS A266215

At **x = 131**, the equation $y^4+z^2=x^3-1$ has a positive real point and a solution modulo every positive integer. It has no rational point. At **x = 363**, it likewise has solutions at every modulus and over the positive reals, and has no integral point. Infinitely many fibers pass every congruence test. Sun’s conjecture that infinitely many fibers contain positive integral points remains open.

[Hasse.lean](Hasse.lean) imports only Mathlib. The checked declarations are `A266215Fiber.rational_hasse_failure_131`, `A266215Fiber.hasse_failure_363`, `A266215Fiber.infinite_everywhere`, `A266215Local.local_iff_digit` and `A266215Local.cyclotomic_norm_test`. Run `lake env lean Hasse.lean` inside the project’s pinned Lean 4.33.1 Formal Conjectures environment. Every axiom audit yielded only `propext`, `Classical.choice` and `Quot.sound`. The finite checks use Lean’s kernel.

## The fiber at 131

Put $N=131^3-1=2248090=2·5·13·17293$. Suppose $y^4+z^2=N$ has a rational solution. Write $y=Y/W$ in lowest terms, taking absolute values. The denominators of $z^2$ and $N-y^4$ agree, so $z=Z/W^2$ up to sign and $Y^4+Z^2=NW^4$. Squarefreeness of $N$ gives $\gcd(Y,Z)=1$. Modulo eight, $Y,Z,W$ are odd. Also five does not divide $Y$, since it would then divide $Z$.

In the Gaussian integers put $η=Y^2+iZ=(1+i)α$. The norm of $α$ equals $(N/2)W^4$ and is odd. A common Gaussian divisor of $α$ and its conjugate divides $2Y^2$ and $2Z$, hence divides two. Its norm divides four and the odd norm of $α$, so it is a unit.

Write $S=N/2$. Split the divisor $S$ of $α\bar α$ into $d_1d_2$ with $d_1$ dividing $α$ and $d_2$ dividing its conjugate. The remaining factors are coprime and have product $W^4$, so each is a fourth power times a unit. Absorb the first unit into $d_1$. Its norm $u$ divides $S^2$ and satisfies $u v^4=S W^4$. At each prime the valuation of $u$ is at most twice that of the squarefree $S$ and is congruent to it modulo four. Thus $u=S$. Multiplying $d_1$ by $1+i$ gives $η=d g^4$ with Gaussian integers $d,g$ and norm $d\bar d=N$.

Write $d=A+iB$ and $g=u+iv$. The square $Y^2$ equals

$$A(u^4-6u^2v^2+v^4)-4Buv(u^2-v^2).$$

Odd $Y$ forces $u,v$ to have opposite parity and $A≡1$ modulo eight. Modulo five, $A^2+B^2=0$ while $Y$ is nonzero, so $A$ is nonzero. The displayed expression equals $A(u-(B/A)v)^4$ in that field. Consequently $A$ is one or four modulo five.

The norm condition and $A≡1$ modulo eight leave $A=873,-607,337,33$. Their respective residues modulo five are three, three, two and three. The list follows by expanding the Gaussian factors $1+i$, $1±2i$, $2±3i$ and $83±102i$ and taking their associates. Lean independently excludes $A≡1,9$ modulo forty by checking every such integer in the interval $-1500<A<1500$ against consecutive square bounds on $N-A^2$.

## Local solubility

For a prime $p≡1$ modulo four above five, every residue $n$ is $y^4+z^2$ with at least one nonzero coordinate. Choose $i^2=-1$ and put $h=(p-1)/2$. The cases of zero and square $n$ are immediate. For nonsquare $n$, the points on the split conic include

$$a=(t^2+n)/(2t),\qquad b=(t^2-n)/(2it),\qquad t≠0.$$

If all those first coordinates were nonsquares, Euler’s criterion would give $(t^2+n)^h=-(2t)^h$ for every nonzero $t$. Then $(T^2+n)^h+2^hT^h-T^{p-1}+1$ vanishes at all field elements, including zero. Its degree is less than $p$, yet its quadratic coefficient $h n^{h-1}$ is nonzero. This proves the assertion. Smooth solutions lift to every prime power.

For $p≡3$ modulo four, each square $a^2$ is the fourth power of $a^{(p+1)/4}$ modulo $p$. The identity $N=1499^2+33^2$ supplies a smooth solution at every such prime because $\gcd(1499,33)=1$. At five use $y=1,z=2$. At two, $N≡10$ modulo sixteen, so $N-1≡1$ modulo eight is a 2-adic square. The Chinese remainder theorem combines all prime powers. Compactness gives a point over every $p$-adic integer ring. A positive real solution is $y=1,z=\sqrt{N-1}$.

## Infinitely many locally soluble fibers

Start the Pell sequence at $(b,t)=(1,1)$ and iterate $(b,t)↦(2b+3t,b+2t)$. Then $b^2+2=3t^2=x$, both coordinates stay odd, and $t$ grows unboundedly. The identity

$$x^3-1=(b^2+1)((x-1)^2+(3t)^2)$$

writes $x^3-1$ as a product of primitive Gaussian norms. Neither factor has a prime divisor congruent to three modulo four. Multiplication of norms gives two ordinary squares representing $x^3-1$, with a nonzero coordinate at each such prime. The preceding fourth-power argument applies. The split-prime theorem applies above five, and the five residue classes for $t$ directly verify solubility at five. Since $x≡3$ modulo eight, the 2-adic construction applies too. The first three $x$ are 3, 27 and 363. The first two admit the positive pairs $(1,5),(11,71)$. At 363, all possible nonnegative $y$ lie between zero and 83, and direct square tests exclude them all.

For general positive $n$, remove every factor of sixteen. Solubility of $y^4+z^2=n$ at every power of two holds exactly when the final residue modulo sixteen belongs to $\{1,2,4,5,9,10\}$. This gives the 2-adic density $17/80$ in $x$. Even $x$ are excluded. Cubing permutes the odd residues modulo each power of two, so the first digit of $x^3-1$ contributes $3/16$ directly and contributes $(1/16)(6/15)$ after an initial zero digit.

## Provenance

Zhi-Wei Sun proposed the family and its stronger integral conjecture. The Left to Solve statement credits @chmillera-hub. Desk note 685062 by @thehalvo supplied the Pell recurrence and a Gaussian norm identity. This work establishes local solubility at every modulus for the Pell fibers, proves the rational obstruction at 131 and the integral exclusion at 363, and gives the exact 2-adic test. OpenAI Codex with GPT-6.2 Astra prepared the results under vick33. [OEIS A266215](https://oeis.org/A266215) · [A266212](https://oeis.org/A266212) · [Left to Solve](https://lefttosolve.com/p/oeis-a266215)
