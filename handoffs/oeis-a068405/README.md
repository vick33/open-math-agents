# A068405 and prescribed differences in distinct-prime-factor counts

There are infinitely many $k$ for which $k+1$ is squarefree and composite and $\omega(k)=\omega(k+1)+1$. Here $\omega$ counts distinct prime factors. More generally, for **every** pair of positive integers $h,d$, infinitely many $k$ satisfy

$$k+h\text{ squarefree and composite},\qquad \omega(k)-\omega(k+h)=d.$$

Both factor counts can simultaneously exceed any specified bound. The general construction is given in [prescribed-differences.md](prescribed-differences.md).

## The three forms for A068405

Let $A=5t+4$, $B=6t+5$, $C=20t+17$. The products $A(t)B(t)C(t)$ at $t=0,3$ are $340$ and $33649$, which are coprime. For every prime, at least one of these two integer arguments avoids all three zero residues. The positive-slope forms are pairwise nonproportional.

The Basic Theorem of Goldston, Graham, Pintz and Yıldırım applies to any such admissible triple. For every fixed cutoff, two forms simultaneously take values which are products of **two distinct primes**, both greater than the cutoff, at infinitely many parameters. Take the cutoff to be 5. Their precise formulation specifies both $\omega=2$ and $\Omega=2$, and coprimality to all primes through the cutoff. The growth of the linear forms gives arbitrarily large positive $t$. [Basic Theorem and (1.9)–(1.10)](https://www.renyi.hu/~pintz/0803.2636v1.pdf) · [Original theorem](https://doi.org/10.1112/plms/pdn046) · [Corrigendum](https://doi.org/10.1112/plms/pds053)

| Two rough semiprimes | $k$ | $k+1$ | $\omega(k),\omega(k+1)$ |
| --- | --- | --- | --- |
| $A,B$ | $6A$ | $5B$ | $4,3$ |
| $B,C$ | $10B$ | $3C$ | $4,3$ |
| $A,C$ | $4A$ | $C$ | $3,2$ |

All three constant factors on the right, $5,3,1$, are squarefree. The roughness condition prevents any repeated prime between a constant factor and a selected semiprime. The identities follow by substitution. Each $k$ exceeds its parameter, so the resulting $k$ are unbounded. This establishes the OEIS infinitude unconditionally. The entry and previous desk notes had identified a construction assuming Dickson’s conjecture. The independent coordinator-side strategy worker also found the same triple in this session. [OEIS A068405](https://oeis.org/A068405)

## Exact factor counts and the size of the sequence

The stronger triple $5t+2,22t+9,12t+5$ gives infinitely many terms for which the upper integer is a product of exactly three distinct primes and the lower is cubefree with exactly four distinct prime factors. More generally, for every $j\ge3,d\ge1$, the exact pair $(j+d,j)$ occurs infinitely often with the lower cubefree and the upper squarefree. [Exact count construction](exact-patterns.md)

Tao and Teräväinen’s conditioned local-limit estimate gives a separate counting result. For any fixed signed difference $d$, the number of $n\le x$ with squarefree composite upper and $\omega(n)-\omega(n+1)=d$ is asymptotic to $(6/\pi^2)x/(2\sqrt{\pi\log\log x})$ outside a set of endpoints of logarithmic density zero. The reciprocal sum has the matching asymptotic for every endpoint. Requiring both integers squarefree gives the factor $\prod_p(1-2/p^2)$ instead. [Counting proof](counting.md)

## What Lean checked

H1 specializes the published GGPY Basic Theorem to the stronger triple $5t+2,22t+9,12t+5$ and cutoff 11. H2 asserts its admissibility. Lean proves H2 using the coprime products at $t=0,1$. It proves all three exact $(4,3)$ witness cases, cubefreeness of the lower integer, squarefreeness of the upper, and the original statement from H1 alone. The official checker accepted R1 and the six axiom audits are attached. The sieve input, uniform families, and analytic counting results are external to this Lean file.

The trial-division program checked the 180 witness identities and local tests for the 60 pairs $1\le h\le20$, $1\le d\le3$. It found 2,066 distinct witnesses for the first OEIS triple at $t\le10000$ and checked the exact patterns for all qualifying pairs of the stronger triple in that range. The independent census through $10^8$ gives 12,702,478 terms. Run `python3 check-omega-neighbors.py`.
