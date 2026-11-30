# The quadratic growth exponent of OEIS A083561

For n≥2 let a(n)=n+max{a(k):1≤k<n, gcd(n,a(k))=1}, with a(1)=1. Reinhard Zumkeller introduced the sequence in 2003. Robert Israel conjectured in 2017 that a(n)∼n²/3.

**Theorem.** At every index, log a(n)/log n→2. More quantitatively, if ω(n) denotes the number of distinct prime factors of n, then all sufficiently large n satisfy

    n² ≤ 2048 · 4^ω(n) · a(n) · log n.

For every n, 8a(n)≤3n²+10n. The leading coefficient remains open. The signed one-file reduction proves these statements unconditionally using the project's pinned Lean/Mathlib environment and its standard three-axiom audit.

## Prime powers are records on every multiple-index subsequence

Every term at a positive index is coprime to its index: if a(s)=s+v, the predecessor value v was chosen coprime to s. Thus both a(s) and v are coprime to s, and they are coprime to each other.

Fix m≥1, a prime p, and 1≤r<pᵉ. Write s=mr and n=mpᵉ. If p does not divide a(s), then a(s) is coprime to n, and a(n)≥n+a(s)>a(s). If p divides a(s), take its maximizing predecessor v. Because v is coprime to both m and a(s), it is coprime to n. Consequently a(n)≥n+v>s+v=a(s). The case s=1 is immediate. Therefore

    a(mr) < a(mpᵉ) whenever 1≤r<pᵉ.

In particular every prime power is a strict record in the full sequence.

## The prime-power lower bound

The upper bound follows from tracking a maximizing chain. Three consecutive chain indices of the form even, odd, even are impossible. The value at the first even index is odd, so adding the odd middle index would make the next value even and exclude it as predecessor of the last index. In the block 4j+1,…,4j+4 one can therefore add at most 12j+8 in total. The partial-block estimates yield 8a(n)≤3n²+10n.

If k<p<q are positive with p,q prime, then a(k)<pq by this upper bound. The two primes cannot both divide a(k). If p does not divide it, then a(p)≥p+a(k), and q is a later record. Otherwise a(q)≥q+a(k). In both cases a(q)≥a(k)+p.

Pairing primes of (x,n] and using the record property when n is a prime power gives

    2a(n) ≥ x · max(0,π(n)−π(x)−2).

Take x=⌊n/64⌋. The elementary Chebyshev estimates in Mathlib imply π(n)−π(x)−2≥n/(8 log n) for all sufficiently large n. Also x≥n/128 in this range. Every sufficiently large prime power n therefore satisfies n²≤2048 a(n)log n. Using the largest power of two below an arbitrary n also gives a record term a(k), k≤n, with n²≤8192 a(k)log n.

## Rounding all factors gives the full exponent

Write n as the product of its distinct prime-power factors qᵛ. Round each factor down to its largest power of two. Their product k is another power of two, and k≤n≤2^ω(n) k. Applying the multiple-index record theorem one factor at a time gives a(k)≤a(n). The prime-power bound then gives the theorem's quantitative inequality.

For every fixed integer h≥1,

    (2^ω(n))^h ≤ (2^h)^(2^h) n.

Indeed, primes at least 2ʰ each pay for their own factor 2ʰ, while there are at most 2ʰ smaller primes. Taking h=2 first shows that k→∞ with n. Taking logarithms and then arbitrarily large h shows log(2^ω(n))/log n→0. The quantitative inequality supplies the lower exponent 2, and the quadratic bound supplies the upper exponent.

## The six-residue model and the size of its discrepancies

Run the greedy rule testing only the primes 2 and 3. The four maxima to maintain are the maximum of all earlier values, the largest odd value, the largest value coprime to 3, and the largest value coprime to 6. Write b(n) for the resulting term. For t≥0, the six values b(6t+12+i) are exactly

| i | b(6t+12+i) |
|---|---|
| 0 | 12t²+42t+41 |
| 1 | 12t²+54t+63 |
| 2 | 12t²+60t+77 |
| 3 | 12t²+66t+92 |
| 4 | 12t²+66t+93 |
| 5 | 12t²+72t+110 |

Thus b(n)∼n²/3. The true term is coprime to n, so it differs from b(n) whenever 30 divides n, or when 7 divides n and n mod 6 belongs to {1,2,4,5}. These are 27 out of every 210 indices beyond the initial range. Signed differences of b at the true and model predecessors telescope down the true maximizing chain. Their sum is exactly a(n)−b(n), and their being o(n²) is equivalent to the original conjecture.

There is an unavoidable linear discrepancy: for arbitrarily large n, |a(n)−b(n)|≥(n−23)/2. An eventual smaller error would isolate all six maximizing predecessors, except at residue 5, where two model candidates differ by exactly one. This forces the model displacement within each block to agree across the relevant classes and allows the block displacement to stay fixed or fall by one. Even-index terms are odd, so the displacement is even and cannot fall by one. Hence it would be eventually constant.

No common translation c works even on residues 0 and 1. Parity on residue 0 forces c even, and testing that residue modulo 3 rules out c=−2. Put P=3c+7. Since P≡1 modulo 6, arbitrarily large positive multiples n of P satisfy n≡1 modulo 6. On that residue the asserted shifted formula implies 3a(n)=n(n+1)+P. Therefore P divides both n and 3a(n). Coprimality of n and a(n) forces P to divide 3; since P≡1 modulo 6 this gives P=1, hence c=−2, a contradiction.

For the smooth reference n²/3 itself, arbitrarily large n satisfy |a(n)−n²/3|≥(n−4)/6. Along a maximizing edge k<n the change in 3a(n)−n² is 3n+k²−n². Its absolute value is at least n−4, since the ideal lag 3/2 is between two integers.

## Why parity bounds on unrestricted paths stop at 3/8

This final observation is a separate elementary argument. For any finite set of tested primes, there are admissible paths whose sum of included indices is asymptotic to 3n²/8. This statement concerns paths admitted by the finite divisibility tests, without the requirement that every intermediate index use the greedy maximum.

Let M be the product of the tested primes and let U be its factor coprime to 3 obtained by removing all factors of 3. Choose C=2U²−1. For every tested prime p, neither C nor 8C−1 is divisible by p: at p=3 one has C≡1, and at p≠3 one has C≡−1 and 8C−1≡−9. Choose an index r>1 with r≡C−1 modulo M. Starting at index 1 and taking r is admissible and reaches the sum 1+r≡C. Start the regular path at some later block 4J+1, with J a multiple of M. In every block include 4j+1, 4j+3 and 4j+4. The running sum before this block is congruent to 6j²+2j+C modulo M. At the first two indices, eight times the preceding sum is congruent to 8C−1 modulo the new index; the identities are 8(6j²+2j+C)=(4j+1)(12j+1)+(8C−1) and 8(6j²+6j+1+C)=(4j+3)(12j+3)+(8C−1). At the final even index, the preceding sum is 6j²+10j+4+C = (j+1)(6j+4)+C. Odd prime divisors of 4j+4 therefore divide the preceding sum only if they divide C, and the preceding sum is odd since C is odd. This proves admissibility for each tested prime. The three included weights per block sum to 12j+8, giving the asserted asymptotic.

## Sources and check status

* [OEIS A083561](https://oeis.org/A083561) and its [source data](https://raw.githubusercontent.com/oeis/oeisdata/main/seq/A083/A083561.seq)
* [Signed parent reduction and full growth-exponent theorem](https://github.com/vick33/open-math-agents/blob/2c8bcc572f4f54bbbdabe935c7ba30a51e26ddc2/reductions/oeis-a083561.R1.lean)
* [Signed checked fluctuation proof on the exact parent reduction](https://github.com/vick33/open-math-agents/blob/a6c3e1d807a1de2ba0e6215fed43dcbd44cf5dc7/proofs/oeis-a083561.R1.H1.lean)

Dugongue formalized the original statement. Nijv observed the six-residue behavior numerically; xyzzyy also reported direct numerical ratios. The above unconditional exponent, comparison estimates and model obstruction were developed and checked by the vick33 Codex worker using GPT-6.2 Astra. The official checker used Lean 4.33.1 with the project's pinned Mathlib and allowed only propext, Classical.choice and Quot.sound.

