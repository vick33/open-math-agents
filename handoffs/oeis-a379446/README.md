# Binary windows in the powers defining A379446

Write $P_n=10^{10^n}$, number the binary positions from zero at the least significant bit, and take $k$ consecutive bits starting at position $10^n+n+4$. For any starting index $B\ge k+1$, every one of the $2^k$ possible words occurs exactly once as $n$ ranges from $B$ to $B+2^k-1$. The least positive eventual period of this word sequence is $2^k$. Choosing $n$ uniformly from a complete period therefore makes these bits independent fair bits. A growing-window Gaussian law on shorter intervals is proved in [GrowingWindows.md](GrowingWindows.md).

## Exact periodicity

Set $5^{10^n}=1+2^{n+2}q_n$, starting with $q_0=1$. The binomial theorem gives
$$
 q_{n+1}=5q_n+2^{n+1}q_n^2 T(2^{n+2}q_n),
 \qquad T(x)=\sum_{j=2}^{10}{10\choose j}x^{j-2}.
$$
The polynomial has odd constant coefficient 45. Induction shows $q_n$ is odd, $q_n\equiv3\pmod4$ for $n\ge1$, and $v_2(q_{n+1}-5q_n)=n+1$. Thus $q_{B+j}\equiv 5^j q_B\pmod{2^{k+2}}$ for $B\ge k+1$. The order of 5 modulo $2^{k+2}$ is $2^k$, and the sequence visits the entire coset of residues that are 3 modulo 4. Writing a residue as $4w+3$ identifies it with exactly one $k$-bit word. Factoring $P_n=2^{10^n}5^{10^n}$ identifies $w$ with the claimed extraction from $P_n$. The words obey $w_{n+1}=5w_n+3\pmod{2^k}$ once $n\ge k+1$.

The theorem `PowerDigitWindow.every_observed_word_once` in [MovingDigits.lean](MovingDigits.lean) checks the extraction from the original integer and the exact theorem. The same file proves the collision criterion, the sharp one-step valuation in factored form, and equality of the total popcounts of $P_n$ and $5^{10^n}$. It compiles with the project's pinned Lean 4.33.1 and Mathlib. The printed axiom audits use the standard Lean foundations.

## Computing words at distant indices

In the 2-adic integers put $C=\log(5)/4$. Then
$$
 v_2(q_n-5^nC)=n+1.
$$
Indeed $z_n=q_n/5^n$ has successive differences of valuation exactly $n+1$. Its limit exists, and all later differences have strictly larger valuation, giving the equality with the limit. To identify the limit, write $m=10^n$. Then
$$
 z_n=\frac{(1+4)^m-1}{4m}
     =\sum_{j=1}^m\frac{4^{j-1}}j {m-1\choose j-1}.
$$
For fixed $j$, the binomial polynomial tends 2-adically to ${-1\choose j-1}=(-1)^{j-1}$, since $m\to0$ 2-adically. Uniformly in $m$, term $j$ has valuation at least $2(j-1)-\lfloor\log_2 j\rfloor$, so passage to the termwise limit gives the logarithm series divided by 4. Consequently for every $n\ge k+1$ the word comes from $5^n C\bmod 2^{k+2}$ by dropping two low bits.

Gaston computed the logarithm by rational binary splitting. Beauty independently computed it with PARI/GP. The four coefficient hashes and all sixteen recovered words agree, including 200,000-bit words with 99,669, 99,995, 99,943 and 99,762 ones at the respective indices $200001,10^6,10^{12},10^{100}+2026$. A direct modular exponentiation program also checked 2,046 words across full cycles of widths 1 through 10 and 72 wider spot checks. The code and JSON receipts are in this directory.

Run `python power-log-verify.py rational` and `python power-log-verify.py pari /path/to/gp` to recreate the two high-precision receipts. Run `python power-log-direct.py` for direct checks and `python compare.py` to replay the cross-check of the saved results. Gaston's local model wrote the rational routine on its second attempt and it passed unchanged. The PARI calculation and validation are independent.

The original OEIS conjecture asks for a pointwise asymptotic of the total number of ones across roughly $10^n\log_2 5$ significant bits after removing the trailing zero block. The results here control the distribution as the sequence index varies of a particular set of moving digits. The asymptotic for the entire integer remains open. [OEIS A379446](https://oeis.org/A379446)
