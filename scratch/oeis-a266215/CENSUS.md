# A Gaussian descent census for OEIS A266215

There are exactly **10,001** integers $x$ between 3 and 1,000,000 satisfying the following conditions: $x\equiv3\pmod8$, $x\not\equiv4\pmod5$, and $N=x^3-1$ is squarefree with no prime divisor congruent to 3 modulo 4. Every corresponding quartic $y^4+z^2=N$ has points over the positive reals and modulo every positive integer. Of these fibers, **2,672 have no rational points** by Gaussian descent. The other **7,329** pass this necessary test. The first excluded fibers occur at $x=131,531,675,915,1011,1067,1403,1587,1595,1875$.

## The mathematical certificate

[GaussianDescent.lean](GaussianDescent.lean) checks two general theorems under the project's pinned Lean 4.33.1. Both use only `propext`, `Classical.choice` and `Quot.sound`.

* `A266215Fiber.admissible_everywhere` establishes all-moduli solubility for the displayed congruence and inert-prime hypotheses, even without squarefreeness. At two, $N-1\equiv1\pmod8$ is a square. At five an elementary table supplies a nonsingular solution. For odd primes congruent to three modulo four, $N$ is nonzero and is a sum of two squares modulo the prime. Every square is then a fourth power. For a prime congruent to one modulo four above five, the split-conic polynomial argument in [the accompanying proof](README.md) supplies a smooth point. Integer Hensel lifting and CRT finish. Compactness gives a point over each ring of p-adic integers, and setting $y=1$ gives a positive real point.
* `A266215General.rational_descent` proves that if $N=2S$ is squarefree, $S\equiv1\pmod4$ and a rational solution exists, then there are **simultaneously** integers $A,B$ with $A^2+B^2=N$, $A\equiv1\pmod8$, and $A$ a nonzero square modulo every prime divisor of $N$.

For the second theorem write $y=Y/W$ in lowest terms and $z=Z/W^2$. The denominators follow by reducing $z^2=N-y^4$. Take absolute numerators and $W>0$. Squarefreeness gives $\gcd(Y,Z)=1$ and reduction modulo eight gives odd $Y,Z,W$. In the Gaussian integers divide $\eta=Y^2+iZ$ by $1+i$. The resulting $\alpha$ has odd norm $SW^4$ and is coprime to its conjugate, because their common divisors divide two whereas their norms are odd. Unique factorization and squarefreeness give $\eta=(A+iB)(u+iv)^4$, $A^2+B^2=N$, as detailed in [the worked example](README.md).

The real coordinate is $F=A(u^4-6u^2v^2+v^4)-4Buv(u^2-v^2)=Y^2$. Modulo eight this forces $A\equiv1$. If $p\mid N$, then $p\nmid Y$, since otherwise $p\mid Z$ as well. In the field mod $p$ one has $A^2+B^2=0$ and the polynomial identity $A^3F=(Au-Bv)^4$. Thus $A\ne0$ and $A=((Au-Bv)^2/(AY))^2$. The same $A$ must work for all the primes.

For squarefree $N=2\prod p$ with all $p\equiv1\pmod4$, all norm representations are the associates of $(1+i)\prod (a_p\pm i b_p)$, with $p=a_p^2+b_p^2$. This gives a finite exact exclusion test. The complete census is computationally certified with the two following independent implementations.

## Reproduction and verification

On Linux with Python 3 and GNU coreutils, run

```sh
python3 census.py 3 1000 small-rerun.json
python3 verify.py small-rerun.json --small
python3 census.py 3 500000 lower-rerun.json
python3 verify.py lower-rerun.json
python3 census.py 500001 1000000 upper-rerun.json
python3 verify.py upper-rerun.json
```

The two range files list every eligible $x$, all odd prime factors and the complete list of surviving signed $A$. Their elapsed times are incidental. The independent verifier finds admissible fibers by sieving the roots of $x-1$ and $x^2+x+1$ modulo primes, computes all square roots of minus one by CRT, recovers the primitive norm representations by Euclidean descent, and checks quadratic characters using reciprocity. Completeness of this representation method is Cornacchia's theorem. For $x\le1000$ the verifier also checks every signed integer $A$ directly by testing $N-A^2$ for squareness, tests residues at 48 moduli, and finds the integral positive controls $x=3,27,147,203$. The small test was run separately on both hosts before scaling. Gaston's half produced 5,302 eligible and 1,401 obstructed fibers. Beauty's half produced 4,699 eligible and 1,271 obstructed fibers. The two independent large check times were 0.296 s and 0.452 s respectively on the recorded runs.

Gaston Qwen3.8-27B-UD-Q5_K_XL produced [the prime-to-Gaussian representation helper](gaston-gaussian-prime.py) in 7.75 s. Beauty Qwen3.6-35B-A3B-UD-Q4_K_M produced [the coefficient enumeration helper](beauty-admissible.py) in 7.05 s. Both first responses were adopted unchanged, with the original timing receipts. The Gaston helper independently passed all 8,977 primes congruent to one modulo four through 200,000. OpenAI Codex with GPT-6.2 Astra under vick33 supplied the mathematics, formal proofs, census driver, independent verifier and cross-checks. The computational census is separate from the two universal kernel proofs. Zhi-Wei Sun proposed the integral family, whose infinitude remains open.

[OEIS A266215](https://oeis.org/A266215) · [Left to Solve](https://lefttosolve.com/p/oeis-a266215)
