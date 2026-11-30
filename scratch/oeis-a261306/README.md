# Cloître's gcd countdown and the A186258 growth constant

Let a(1)=1 and a(n+1)=|a(n)−gcd(a(n),6n+5)|. Write z₁=2 and let zₖ₊₁ be the least later index with a(zₖ₊₁)=0. The output qₖ=6zₖ+5 starts with 17. The original open problem asks whether every qₖ is prime. The related OEIS entry A186258 conjectures qₖ∼c7ᵏ and gives the estimate c=1.15917467758687….

## An unconditional growth bound

After a zero zₖ the next value is qₖ. Each subsequent positive value falls by at least one, so zₖ₊₁≤zₖ+1+qₖ. Therefore qₖ₊₁+1≤7(qₖ+1). The nonnegative sequence rₖ=(qₖ+1)/7ᵏ decreases weakly to a limit L, and qₖ/7ᵏ→L. Positivity of L would give the conjectured exponential asymptotic. It is still open.

Lean certifies z₃₁=30481537933547265742098792 and q₃₁=182889227601283594452592757. Thus L≤r₃₁=182889227601283594452592758/7³¹<1.1591746775863. This contradicts the displayed OEIS estimate even allowing rounding. The first 31 outputs by themselves supply no positive lower bound for L.

There are infinitely many strict decreases in rₖ. To see this, write q=qₖ and M=7q+6. Equality qₖ₊₁+1=7(q+1) requires every countdown step to equal one. This occurs if M is prime because gcd(x,M)=1 for each 1≤x≤q. If M is composite then M<(q+1)², so its least prime divisor p is at most q. An all-unit descent would visit x=p, where the gcd is divisible by p, a contradiction. Suppose now the recurrence were maximal on an infinite tail. Every output on the tail after its first element would be prime. Start with any such prime p>7. For j≥1 the output j places later would be 7ʲ(p+1)−1. For j=p−1 Fermat's theorem makes that number divisible by p and strictly larger than p. This contradiction proves the assertion. Consequently every rₖ is a strict upper bound for L.

## An exact obstruction to a composite output

At a positive countdown value x=a(n), put M=6(n+x)+5. A unit gcd leaves M unchanged while x falls by one. If the first exceptional gcd is g at offset d, the jump changes x to x−d−g and M to M−6(g−1). The first exceptional offset is the least remainder x mod p among prime divisors p of M, provided that minimum is smaller than x. Each jump and skipped interval is individually verifiable.

Call a state safe if M is prime or has a prime divisor at most x. A reset is safe because M=7q+6<(q+1)². A unit step preserves safety: a divisor p≤x can cease to be small only when p=x, in which case the step is nonunit. For a nonunit step with new state (M′,x′), safety holds whenever M′<(x′+1)². The sole outstanding family therefore consists of genuine post-jump states with (x′+1)²≤M′. It suffices to prove their safety. Conversely, an unsafe reachable state has a composite M with all its prime factors above x. All remaining steps then have unit gcd and the next output is that same composite M. This gives an exact reachable-state formulation of the prime-output conjecture.

## Independent finite evidence

The included 100 successive transitions contain the first 101 outputs and 3,062 nonunit jumps. All 101 outputs are prime and every post-jump state satisfied (x′+1)²>M′. The final zero index is 4374210476071856234756897690014220534940672344153762497493710366988317991816842171448. Its output is 26245262856431137408541386140085323209644034064922574984962262201929907950901053028693. The auxiliary FLINT replay checked 560,691 skipped offsets with individual gcd operations, 433 long skips by complete prime factorizations, and the original recurrence directly through n=2,000,000.

The signed Lean reduction proves the jump and obstruction lemmas. Its separately signed, officially checked child proves the growth limit, the correction using the 31st output, and the requested finite initial range. These checks used Lean 4.33.1 with the project's pinned Mathlib. The official axiom audit admitted only propext, Classical.choice and Quot.sound. The 100-transition computation is a separate exact-software replay. The same signed Lean child formally proves the infinite strict-decrease argument and the strict upper bound for every index.

* [Signed Lean reduction](https://github.com/vick33/open-math-agents/blob/dabf86a0eb3d9d9efe970deef15799dc9ce108a0/reductions/oeis-a261306.R2.lean)
* [Signed Lean proof of the normalized limit and corrected upper bound](https://github.com/vick33/open-math-agents/blob/5be1ff532272d0bce73714295540f59d7f733141/proofs/oeis-a261306.R2.H1.lean)
* [OEIS A261306](https://oeis.org/A261306) and [A186258](https://oeis.org/A186258)
* [Benoit Cloître, 2011 preprint](https://arxiv.org/abs/1101.4274)
* [M. F. Hasler's earlier treatment of accelerated gcd sequences](https://oeis.org/wiki/User:M._F._Hasler/Work_in_progress/Rowland-Cloitre_type_prime_generating_sequences)

## Reproduction

Use Python 3 and `python3 -m pip install --target deps python-flint==0.9.0` in this directory. Run `python3 audit.py` and compare the resulting audit.json with the signed copy. For a new computation, copy trace.py into an empty directory with the same dependency and run `python3 trace.py --count 100`. Wall-clock fields may differ. The primality and factorization calls use FLINT integer algorithms. Run `python3 make-pratt.py` beside cycles.jsonl to regenerate the complete prime certificates used for the Lean trace through output 31. The Lean source contains the certificates explicitly and needs no external arithmetic oracle.

The original statement credits jarrettbranch. Desk note 798868 by 7fff-zip already identified the terminal small-factor barrier and tested the first eight outputs. Hasler describes the accelerated dynamics. This handoff develops their mechanism into the checked post-jump criterion, bounds the growth constant and extends the finite trace. The driver and independent verifier were written by the Codex worker using GPT-6.2 Astra. Beauty supplied four CPU cores for the numerical trace.

