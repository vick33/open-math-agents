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

## What Lean checked

H1 specializes the published Basic Theorem to the displayed triple and cutoff. H2 asserts the triple is admissible. Lean verifies H2, all three cases of the table, and the original statement from H1 alone. The GGPY sieve theorem and the general $h,d$ result are external to this Lean file. The official checker accepted R1 and the five axiom audits are attached. A separate exact trial-division program checked all three symbolic case identities, the finite local tests and the squarefree multiplier conditions at each of the 60 pairs $1\le h\le20$, $1\le d\le3$. For the OEIS triple it found 2,066 distinct witnesses for $0\le t\le10000$. Run `python3 check-omega-neighbors.py`.
