# Every positive distance recurs for consecutive five-almost-primes

Let Ω count prime factors with multiplicity. For **every** h≥1 and **every** k≥5 there are infinitely many x for which

$$\Omega(x)=\Omega(x+h)=k,\qquad \Omega(x+j)\ne k\quad(0<j<h).$$

The result also holds for k=4 if 4 divides h, or if h is odd and there is a twin-prime pair p,p+2 with p(p+2) not dividing h. In particular the odd assertion holds for every odd h not divisible by 15. The case k=3 is the subject of A131939 and has the separate sum-free obstruction in the companion README.

Goldston, Graham, Pintz and Yıldırım proved the prescribed common Ω counts at pairs of integers with shift h, including all k≥5. Their Theorems 9 and 12 supply the background for this strengthening. The further claim here is that the two integers are consecutive within the Ω=k sequence. The proof below handles each of the three possible successful pairs, including the case in which a third marked site occurs inside a scaled interval. Their Basic Theorem on positive linear forms gives two simultaneous semiprimes in an admissible triple. [Paper](https://users.renyi.hu/~pintz/0803.2636v1.pdf), [journal version](https://doi.org/10.1112/plms/pds053)

## Three intervals with the same gap

Start with the three integers X₀=m, X₁=m+2h, X₂=m+5h. Arrange m divisible by 2 and 5, and m+2h divisible by 3. Then the integer endpoint pairs (X₀/2,X₁/2), (X₁/3,X₂/3), (X₀/5,X₂/5) all have distance h. Our construction will provide arbitrarily large m such that at least two of the Xᵢ have Ω=k+1. It will also force Ω(m+j)≥k+2 for every 0<j<5h except the marked value j=2h.

Call a marked site active if its Ω is k+1. If X₀ and X₁ are active, divide both by 2. Every original numerator strictly between them is unmarked, so no intermediate integer after division has Ω=k. The same reasoning applies to X₁ and X₂ with divisor 3. The only other possibility has X₀ and X₂ active and X₁ inactive. Divide by 5. If X₁/5 happens to be an integer inside that interval, its Ω differs from k precisely because X₁ was inactive. The other interior numerators are protected. These three cases give the conclusion. Finitely many small x cannot account for arbitrarily large m because x≥m/5. The complete k≥5 theorem is verified in `UniformAlmostPrimeGaps.lean`. Its only explicit hypothesis is the weakened GGPY Basic Theorem stated in that file. `every_gap_recurs` includes the CRT construction, admissibility and adjacency, and its axiom report lists `propext`, `Classical.choice`, and `Quot.sound`. The additional k=4 assertions below are written proofs.

## Small-prime valuations

For the three offsets 0,2h,5h prescribe residues for m modulo powers of 2,3,5. Write g_i for the part of X_i supported on these primes, including their full multiplicity.

Choose m even. If h is odd, choose the residue modulo 8 so one of X₀,X₁ has 2-adic valuation one and the other has valuation two. Either assignment is possible because their difference is twice an odd integer. Then X₂ is odd. If 4 divides h, take m≡2 modulo 4; all three valuations are one. If h is twice an odd number, choose m≡4−5h modulo 8; then X₀ and X₁ have valuation one and X₂ has valuation two. All valuations at 2 are at most two.

Take m≡−2h modulo 3. Of the three lifts modulo 9, at most two are forbidden by requiring none of the Xᵢ be divisible by 9. Indeed if 3 does not divide h, X₀ is already a unit, and if 3 divides h then X₁ and X₂ have the same residue modulo 9. Finally take m≡0 modulo 5 and choose a lift modulo 25 at which none of the three Xᵢ is divisible by 25. At most three of the five lifts are forbidden. The local choices combine by CRT.

Each g_i now has at most four factors with multiplicity, at most two at 2 and one each at 3 and 5. Thus Ω(g_i)≤k−1 for k≥5. For 4|h, each has at most three already. For odd h with 15 not dividing h, the two even sites X₀ and X₁ have, before an optional extra factor of 2, mandatory contributions from 2 and respectively 5 or 3. The extra small prime at X₀ can occur only if 3|h, and the extra at X₁ only if 5|h. At least one of the two sites therefore has room for the second factor of 2 without exceeding three in total. Assign it there. X₂ is odd and has only 3 and 5.

For an arbitrary odd twin-prime pair p,p+2 the same construction takes sites 0,2h,(p+2)h and divisors 2,p,p+2. The same valuation count applies when p(p+2) does not divide h. Any additional prime ℓ≤3 outside the assigned divisors may be incorporated by avoiding all marked sites modulo ℓ whenever possible; this last point deserves care specifically for ℓ=3. If p>3 is the smaller twin prime, then p≡2 mod 3 and p+2≡1 mod 3. For 3∤h the residues 0,2h,(p+2)h are then all distinct modulo 3. Choose m so the uniquely 3-divisible marked site is X₂, which is odd, and lift to give it 3-adic valuation one. For 3|h choose m so all three are units modulo 3. X₂ already has the two prime factors p and p+2 and so has room for this extra 3. The other two sites still meet the bound of three by assigning their second factor of 2 as above. All further primes outside 2,3,p,p+2 exceed three.

## Forcing the sites and the interior

Take a modulus D initially divisible by sufficiently high powers of the small primes just used, so each prescribed valuation is fixed. For each marked site choose a separate fresh prime q_i exceeding the span and all small primes. Impose on X_i an exact power q_i^{e_i} with e_i=k−1−Ω(g_i), omitting the new modulus if e_i=0. One can impose X_i≡q_i^{e_i} mod q_i^{e_i+1}. Other marked offsets differ by nonzero integers smaller than q_i, so they are units mod q_i. This makes B_i=g_i q_i^{e_i} divide X_i and Ω(B_i)=k−1. For each unmarked site j choose a separate new prime r_j greater than the span, and force r_j^{k+2} to divide m+j. It does not divide any marked site. Enlarge D to include all corresponding moduli and choose a simultaneous residue m₀ by CRT. Work on m=Dt+m₀.

The three integral affine forms F_i(t)=X_i/B_i have positive slopes, and their constant terms are coprime to D by the exact valuations. They are nonproportional because the three original X_i have equal slopes and distinct offsets. Each p|D is avoided at t=0. For a prime p not dividing D, one has p≥5, and at most three residues of Dt+m₀ are forbidden. Thus the triple is admissible. The GGPY Basic Theorem supplies arbitrarily large t for which at least two F_i(t) have Ω=2. This gives the two active marked sites as claimed. The argument does not assert that a specified pair of prescribed forms is simultaneously semiprime.

For h≤256 the corresponding Ω=3 existence assertion has also been checked by explicit individual witnesses. The finite archive includes 336 large endpoint prime certificates and independent replay of their 32,059 elliptic steps. [Signed finite certificates and verifier](https://github.com/vick33/open-math-agents/blob/e172d498c6ee86c65a3b70d7fccd53f9268c7571/handoffs/oeis-a131939-finite-gaps/README.md)
