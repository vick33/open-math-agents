# Positive density in the image of n + Ω(n)

Let Ω count prime factors with multiplicity and let ω count distinct prime factors. For each fixed 0<α<1 there is cα>0 such that, uniformly for large x and x^α ≤ y ≤ x, at least cα y integers in (x,x+y] have the form n+Ω(n). The same statement holds for n+ω(n). In particular the sequence in the formal statement A337455 has a(n) ≪ n. For initial segments a single positive-lower-density subset lies in the images of every nonnegative additive w satisfying w(p)=1 on primes.

The conjecture printed on the OEIS entry concerns the **image**. The first page of Kucheriaviy's paper defines E as the **complement** and conjectures |E∩[1,N]| ≫ N. The claim proved here is the stated OEIS and Left to Solve image bound. Kucheriaviy's complement conjecture is a separate assertion. [OEIS A337455](https://oeis.org/A337455) · [Kucheriaviy, arXiv:2203.12006](https://arxiv.org/pdf/2203.12006)

## Typical sources in a short interval

Put L=log log x and first use an interval I=(x,x+y/2]. We may use α/2 in all short-interval estimates to absorb the fixed factor 1/2. Write z=x^(α/10) and u(n)=∑_{p≤z}1_{p|n}. Elementary interval counts for multiples give mean M=∑_{p≤z}1/p=L+Oα(1). Expanding the centered square term by term gives ∑_{n∈I}(u(n)−M)^2 ≪ yL+z². The O(1) errors for each pair of distinct primes sum to O(z²), and diagonal variances sum to O(yL+z). An integer in I has at most Oα(1) prime factors larger than z, even counted with multiplicity. Thus ∑_{n∈I}(ω(n)−L)^2 ≪α yL.

Similarly the mean of Ω(n)−ω(n) is Oα(1). For primes p≤z, sum 1_{p^j|n} over j≥2 and p^j≤2x. The main terms have total O(y) since ∑_p 1/[p(p−1)] converges. There are O(z log x) integer-pair floor errors. Larger prime factors contribute Oα(1) per source. Choosing D and A sufficiently large in terms of α, a positive fraction of I consists of odd n with |ω(n)−L|≤A√L and Ω(n)−ω(n)≤D. Indeed half of I is odd up to O(1), and the combined exceptional proportion is smaller than one quarter by Markov's inequality. One value d∈[0,D] therefore gives ≫α y such sources, forming S. On S put F(n)=n+Ω(n)=n+ω(n)+d. All outputs lie in (x,x+y] for x large. On replacing F(n) by n+ω(n) the same population works.

For initial segments one may take S to consist of odd squarefree sources with typical ω. The odd squarefree integers have density 4/π². A sufficiently large A removes fewer than half of them by the preceding variance calculation, also on (x,2x]. On S every additive w taking value 1 at each prime agrees with ω, independently of its values on nonsquarefree prime powers.

## Uniform upper estimates on collisions

If F(n)=F(n+h) with n,n+h∈S and h>0, then h is even and h=ω(n)−ω(n+h)≤2A√L. For fixed h and k=ω(n), set Q₁(T)=T and Q₂(T)=T+h. These primitive irreducible linear forms are distinct, coprime over ℚ, and their product has no fixed prime divisor: 2 is avoided at odd inputs since h is even, and each p≥3 has at most two roots. The coefficients of the product have height max(1,h), hence x≥c₀‖Q‖ for all shifts in our range. Its leading coefficient is 1 and its discriminant is h². Each linear factor has exactly one root at every prime, so the Mertens constants M₁ and M₂ in Tenenbaum's notation can be taken absolute. At every p|h the product has exactly one distinct root; therefore βD/φ₀(βD)=h/φ(h). Applying Theorem 1 and Remark (ii) of Tenenbaum with r=g=2 and fixed R=2 gives uniformly for the relevant k,k−h

$\#\{n\in I:\omega(n)=k,\ \omega(n+h)=k-h\}\ll_\alpha (h/\varphi(h))^K y/L.$

Indeed each Poisson mass e^(−L)L^j/j! is ≪1/√L, from Stirling's bound at its mode. In the retained window both counts lie between 1 and 2L for large x. This argument uses a local upper estimate only. [Tenenbaum, J. Number Theory 182 (2018), Theorem 1 and Remark (ii), corrected text](https://tenenb.perso.math.cnrs.fr/PPP/omegas-conjoints.pdf)

For fixed K, the mean of (h/φ(h))^K over h≤H is bounded. Expand the product over p|h using b(p)=(1−1/p)^(−K)−1≥0. Summing over squarefree divisors d and bounding the count of multiples by H/d gives an upper bound H∏_p(1+b(p)/p). This Euler product converges since b(p)=O_K(1/p).

For each shift there are Oα(√L) possible k. Summing the upper local estimates over those k and 1≤h≤2A√L gives Oα(y) off-diagonal pairs, since the singular factor has bounded mean. The diagonal contributes O(y). Cauchy–Schwarz bounds the number of distinct outputs from below by |S|² divided by the number of ordered colliding pairs, so |F(S)|≫α y.

Taking an interval of length comparable to x yields a positive lower density and then the required bound on the increasing enumeration. The positive-density estimate concerns representable numbers and leaves open the existence or value of their natural density.


## Arbitrary positive-density input sets

The argument gives more than density of the whole image. Fix 0<θ≤1. For all sufficiently large x, if a subset T of (x,x+y] has at least θy elements, its image under n↦n+Ω(n) contains ≫α θ⁵y distinct integers. For n↦n+ω(n) the bound is ≫α θ³y. Constants in these two lower bounds can be chosen independently of θ; the starting threshold may depend on α and θ.

In the variance estimate discard the sources with |ω(n)−L|>A√L using A=Cα/√θ, and discard Ω(n)−ω(n)>D using D=Cα/θ. With Cα large the total discarded population is <θy/2. Keep the more common parity so every collision has even shift. For Ω also retain a most common d=Ω−ω; its class has size ≫α θ²y. For ω the retained size is ≫θy. For fixed θ and large x the population still lies between 1 and 2L, so Tenenbaum's constants use the same fixed R=2. The number of shifts times the number of counts per shift is O(A²L), giving collision energy Oα(A²y). Cauchy–Schwarz yields the asserted exponents. Each retained output lies above x and at most x+y+Oα,θ(L), hence the same lower-order bound holds inside the original interval. Consequently the inverse image of a set of zero upper asymptotic density under either map also has zero upper asymptotic density.

## Verification boundary

The official one-file reduction checks the finite collision proof, Cauchy–Schwarz and the passage to the problem's exact increasing sequence. H1 is the central squarefree population on a dyadic interval; its written derivation is above. H2 is the displayed specialization of Tenenbaum's theorem, and H3 is the bounded average of the local singular factors. The paper establishes all three. The accompanying `MeanSingular.lean` also proves H3 in full, including the finite Euler product, counting prime divisibility conditions and the summable-square bound. Its only kernel axioms are `propext`, `Classical.choice`, and `Quot.sound`. H1 and H2, and the general short-interval statement, are justified in writing.


Two independently structured segmented enumerations also measured the exact occupancies g(v) for every positive v≤10¹¹. The Ω image contains 67,001,162,086 distinct outputs, with 32,998,837,914 missing and ∑g(v)²=181,467,425,514. The ω image contains 68,510,206,349 distinct outputs, with 31,489,793,651 missing and ∑g(v)²=174,928,915,976. Both first moments are 99,999,999,996. The counts are finite observations. The independent census receipt SHA-256 is `71ccdee0780dc16840692fd0c919973ad7f7405855ba7a2c65f45491bf055caa`.
