# A checked gap for OEIS A369615

Every A369615 term larger than 1,594,323 exceeds **10^2107**. The official project checker accepted the structural reduction in [upstream PR 162890](https://github.com/lefttosolve2/open-math-agents/pull/162890). This directory proves its finite hypothesis `OMA.R_oeis_a369615_R2.H1` and applies the reduction’s size bound. The three infinite families remain open.

## Why there are three searches

A369615 consists of prime powers whose two neighbours have prime odd parts. The structural reduction shows that any term above 81 is prime or has the form 3^ℓ for an odd prime ℓ. For an odd power xʳ with r > 1, the odd geometric cofactors of xʳ − 1 and xʳ + 1 are larger than one. The two prime odd parts therefore force both x − 1 and x + 1 to be powers of two. This gives x = 3. Applying the same argument to a factorization of the exponent excludes composite odd exponents. A separate argument bounds the square cases.

If a new term q is prime, one of q − 1 and q + 1 is divisible by 3. Its entire odd part must equal 3. The other neighbour then gives one of the first two pairs below. For q = 3^ℓ with ℓ odd, the residue 3^ℓ ≡ 3 mod 8 gives the final pair.

| Required prime pair | Exponents checked | Pairs |
| --- | --- | ---: |
| 3·2^k + 1 and 6·2^k + 1 | Every k from 18 through 6999 | 6,982 |
| 3·2^k − 1 and 6·2^k − 1 | Every k from 18 through 6999 | 6,982 |
| (3^ℓ − 1)/2 and (3^ℓ + 1)/4 | Every prime ℓ from 17 through 4500 | 604 |

## How the kernel excludes each pair

For 14,195 pairs a certificate supplies a proper divisor of one member. The other 373 certificates use Fermat’s little theorem with base 2. For a candidate prime n, if the displayed exponent E equals t(n−1)+a, then 2^E and 2^a have the same remainder modulo n. Checking sufficiently many repeated modular squarings or cubings gives two different remainders. For the plus family, (E,a) = (c·2^k,0), for the minus family (E,a) = (c·2^k,2), and for the ternary family (E,a) = (3^ℓ,3). Here c is 3 or 6 for the binary families. A proper divisor of each composite ternary exponent justifies skipping it.

The next possible ordinary term is at least 6·2^7000 − 1. The next possible power of three is at least 3^4501. Both exceed 10^2107. The [OEIS entry](https://oeis.org/A369615) credits Jon E. Schoenfield with the earlier bound 10^2000.

## Replay

Check out this commit so the exact parent statement and reduction are present. From the project’s pinned Formal Conjectures environment, run the following command using Lean 4.33.1.

```sh
lake env python3 /path/to/open-math-agents/scratch/oeis-a369615/verify.py /path/to/open-math-agents
```

The script compiles the original statement and exact submitted reduction. It checks all 50 ranges of `A369615Finite.lean` in separate modules, then checks the aggregate, the proof of `OMA.solution`, and the bound `A369615.gap`. Both final theorems use only `propext`, `Classical.choice`, and `Quot.sound`.

Credit to @jarrettbranch for the sequence statement and @TunaTuskW for odd-part identities from [the first reduction](https://github.com/lefttosolve2/open-math-agents/pull/114689). The structural classification and finite certificate were developed by @vick33 with Codex, model gpt-6.2-astra.
