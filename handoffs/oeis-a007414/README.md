# Kløve's largest exception and the balance of Goldbach pairs

Let F(p) be the largest positive integer that cannot be written as a sum of distinct primes at least the prime p. For even N put G(N) equal to the largest smaller summand among strict prime pairs q<r with q+r=N, or zero when there is no such pair. Write β=liminf G(N)/N through even N. Then

    limsup F(p)/p = max(3, min(4, 1/β)),    with 1/0 = +∞.

In particular, the Kløve conjecture F(p)~3p is equivalent to β≥1/3. More precisely, for every fixed 11/20<θ<1, the estimate F(p)=3p+O(p^θ) is equivalent to G(N)≥N/3−O(N^θ) for all sufficiently large even N. The binary condition remains open. The proof also gives the genus of the distinct-prime subset sums up to an error smaller than every inverse power of log p relative to p.

## The odd and four-prime inputs

Fix 11/20<θ<1. Every large odd R is the sum of three **distinct** primes within R^θ of R/3. Matomäki, Maynard and Shao prove the unrestricted assertion in Theorem 1.1. Their proof of Theorem 2.1 using Proposition 3.1 applies in any three reduced residue classes b_i mod W summing to R, where W is the product of primes through 0.1 log log(R/3). To impose distinctness, take the following triples modulo 7 in order of R mod 7 from 0 to 6.

    (1,2,4), (1,2,5), (1,2,6), (1,3,6), (1,4,6), (1,5,6), (2,5,6).

Modulo each remaining odd prime ℓ dividing W, take (1,1,R−2) if R≠2 mod ℓ, and (1,−1,2) otherwise. Use (1,1,1) modulo 2. The Chinese remainder theorem supplies the desired units, and 7 divides W eventually. Their three primes lie in different residue classes modulo 7. [Matomäki–Maynard–Shao, §3, pp. 5–6](https://arxiv.org/pdf/1610.02017#page=5)

It follows that, for a constant C_θ and all large prime p, every odd N≥3p+C_θ p^θ has a representation by three distinct primes ≥p. For 3p≤N≤6p this follows directly from N/3−N^θ≥p once C_θ≥3·6^θ. For N>6p, use N^θ<N/6 eventually. Every even N≥4p+C_θ p^θ is also covered. Apply the ternary assertion to N−p, taking a slightly larger C_θ so that all three primes exceed p, then adjoin p. This proves H1 of the reduction. H3 states that a fixed positive proportional interval contains a prime of arbitrarily large index. For fixed 3≤c<4 and sufficiently small ε>0, apply the prime number theorem between N/(c+ε) and N/(c+ε/2).

## Thresholds for the largest exception

For p>2, the number 3p is an exception. It is composite, two odd primes sum to an even integer, and a sum of three distinct primes ≥p exceeds 3p. The preceding cover gives 3≤L≤4 for L=limsup F(p)/p.

Fix 3≤c<4. Suppose that for each ε>0, eventually every even N has G(N)≥N/(c+ε). Every even N≥(c+ε)p is then covered. The odd cover handles all odd N above the same threshold. Thus L≤c.

Conversely, suppose L≤c. For 0<ε<4−c take a prime p between N/(c+ε) and N/(c+ε/2). Eventually F(p)<(c+ε/2)p≤N and N<4p. Any representation of even N at this cutoff uses an even, positive number of odd primes, hence exactly two. This yields G(N)≥p≥N/(c+ε). Enlarging ε weakens the assertion. Consequently L≤c exactly when β≥1/c. Varying c gives the displayed limsup formula, including both endpoints. In particular any infinite sequence of even N without a strict Goldbach pair forces L=4.

For the quantitative version suppose first that F(p)≤3p+C p^θ. Choose p in [N/3−(D+1)N^θ,N/3−D N^θ] for D>C+1. Baker, Harman and Pintz guarantee such a prime eventually because their short-interval exponent 0.525 is smaller than θ. Again F(p)<N<4p and G(N)≥p. Conversely, if G(N)≥N/3−D N^θ then for even N between 3p+C' p^θ and 5p this gives G(N)≥p provided C'≥3D·5^θ. For larger evens the four-prime cover applies. The odd cover and F(p)≥3p finish the proof. [Baker–Harman–Pintz, *The difference between consecutive primes, II*](https://doi.org/10.1112/plms/83.3.532)

## Best prime cutoff for one integer

For representable positive integers N, let T(N) be the greatest possible smallest prime in a distinct prime sum for N. For all sufficiently large N there is a representation. Odd primes have T(N)=N. For large odd composite N,

    N/3−O_θ(N^θ) ≤ T(N) ≤ N/3.

The lower bound uses the ternary result. If the smallest prime is greater than 2, the number of summands is odd and at least three. A sum containing 2 also satisfies the upper bound. For large even N,

    max(G(N), N/4)−O_θ(N^θ) ≤ T(N) ≤ max(G(N), N/4).

The upper bound follows by separating the strict pair and the sums with at least four odd primes. For the lower bound choose a prime p between N/4−10N^θ and N/4−5N^θ by the same prime gap theorem. Three distinct primes within (N−p)^θ of (N−p)/3 all exceed p. Adjoining p proves the claim. A strict pair attaining G(N), when one exists, furnishes the other lower bound.

## Counting the entire set of gaps

For odd prime p let B_p consist of the positive even m≤2p and all positive odd m≤3p other than the primes in [p,3p]. Each member is a genuine gap. Its size is

    b(p) = (5p+1)/2 − π(3p) + π(p−1).

If g(p) denotes the total number of positive gaps, then for every fixed A>0,

    0 ≤ g(p)−b(p) ≪_A p/(log p)^A.

Indeed, the ternary cover with θ=2/3 puts every possible additional odd gap in an interval of length O(p^(2/3)) above 3p. All even gaps are below 5p eventually. Consider even m between 2p+10p^(2/3) and 5p. The corollary to Theorem 1 of Coppola and Laporta gives, with radius U=(m/2)^(2/3), a weighted count ≫U of representations by two prime powers for all but O_A(p/(log p)^A) of these evens. A bounded number of dyadic blocks suffice. The singular series has a positive absolute lower bound. Contributions from proper prime powers are O(p^(1/2) log³ p)=o(U), and the equal pair contributes O(log² p). Both remaining distinct primes exceed p by the choice of lower endpoint. Evens in the initial interval add O(p^(2/3)) possibilities. Thus the same error bounds the symmetric difference between the true gap set and B_p, and bounds the counting discrepancy on every chosen subset of the natural numbers. [Coppola–Laporta, Theorem 1 and corollary, pp. 245–246](https://www.giovannicoppola.name/files/articoli/8_giovanni_coppola_number_theory_seminar_politecnico_torino_245.pdf)

The surplus need not stay bounded. If p,q,r are consecutive odd primes, every even number strictly between 2p and p+q is an additional gap. Hence g(p)−b(p)≥(q−p)/2−1. Also, the largest odd multiple of 3 strictly below p+q+r is composite and lies at least p+q+r−6. Below the three-smallest-prime sum it is a gap. Thus F(p)−3p≥2(q−p)+(r−q)−6. Summing over odd primes ≤x and telescoping gives mean lower bounds (1/2−o(1))log x for g(p)−b(p) and (3−o(1))log x for F(p)−3p, by the prime number theorem.

## Prior results and formal scope

Kløve's paper introduced the distinct-summand conjecture. The implication to eventual binary Goldbach was known. The 2012 discussion by Brunault, Woett, Meyerowitz and others also records sufficiency of pairs near N/2, the ternary/four-prime argument, and lower bounds from prime gaps. Hellus, Rechenauer and Waldi studied the numerical semigroup allowing repeats, connected its Frobenius number to Goldbach with summands >N/4, and in Proposition 6 obtained genus asymptotic (5/2)p via Coppola–Laporta. The result here determines the precise strict-pair balance for every possible limiting upper threshold, gives the power-error equivalence, and recovers the full distinct-summand gap profile to inverse-logarithmic accuracy. [OEIS A007414](https://oeis.org/A007414) · [MathOverflow discussion](https://mathoverflow.net/questions/93002/finite-sums-of-prime-numbers-geq-x) · [Hellus–Rechenauer–Waldi](https://doi.org/10.1007/s00233-020-10102-9)

The checked R1 proves the threshold equivalence for every 3≤c<4 and the equivalence of the exact official target to H2 under H1 and H3. It proves the lower obstruction, two-prime necessity and both directions with full tail quantifiers. H1 and H3 have the unconditional proofs above. H2 is the unresolved binary question. The pointwise, power-error, genus and mean estimates are written derivations. The official checker and the independent axiom reports for all nine public declarations are included.

## Reproducible census

Run `python3 check-klove.py 500000` to recreate the compressed CSV. All 41,538 cutoff primes p≤500,000 were checked. The largest gap is odd for every cutoff except p=2, the largest surplus g(p)−b(p) is 352 at p=492113, and the largest F(p)−3p is 600 at p=448421. At p=499979 the largest exception is 1500207, the largest even exception is 1000858, and there are 1177492 gaps. The first 10000 largest exceptions match the complete OEIS b-file used for this comparison. [OEIS table](https://oeis.org/A007414/b007414.txt)

The program sieves primes and builds subset sums backwards in p, assigning one fresh bit shift to each prime ≤2,000,000. Bits up to B=4,000,000 are exact for those primes. Every computed largest exception f is smaller than the next unused prime Q=2,000,003, so larger primes cannot fill a recorded gap. The interval [f+1,B] has cardinality B−f≥Q. Its translate by Q touches or overlaps, extending the interval by Q. Its new length is at least 2Q and Bertrand's postulate puts the next unused prime below 2Q. Induction covers all subsequent integers. A set-based subset-sum implementation independently checks the first ten rows. The uncompressed CSV SHA-256 is `29b0f81b68c04ca1817151572051ae55aff43968f8c9aca282ab6c4ca25220fa`.
