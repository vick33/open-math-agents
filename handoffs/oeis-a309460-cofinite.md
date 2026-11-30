# Cofinite coverage of the divisor-concatenation counts in A309460

For positive integers a,b write C(a,b)=a·10^d(b)+b, with d(b) the decimal length of b. Let N(m) count ordered pairs (a,b) of divisors of m for which C(a,b) is prime. Distinct ordered pairs count separately. The [OEIS entry](https://oeis.org/A309460) asks whether every positive integer is a value of N and whether each such fiber is infinite.

**Theorem.** Every nonempty fiber of N is infinite. There exists an integer m₀ such that, for every positive multiple m of m₀, there are arbitrarily large primes p with N(mp)=N(m)+1. In particular every n≥N(m₀) has infinitely many representations. The assertions for the remaining finite interval are unresolved here.

## Repeating an attained count

Fix m>0. Let M be the product of all C(a,b) with a,b dividing m and gcd(b,10)=1. These factors exceed 1 and are coprime to 10. Let L tend to infinity through multiples of φ(M). Choose a prime p≡1 mod M in the interval

  10^L < p < (1+1/(m+1))10^L .

This follows from the prime number theorem in arithmetic progressions with the modulus fixed: the difference of the asymptotics at the endpoints tends to infinity. For large L, p>m. For each divisor b of m, b< b(1+1/(m+1))< b+1≤10^d(b), so d(pb)=L+d(b).

The divisors of mp are exactly a and pa for a|m, with disjoint halves. When both components contain p, the concatenation is a proper multiple of p. If the second divisor ends in an even digit or 5, its concatenation is composite. Otherwise both C(pa,b) and C(a,pb) are congruent to C(a,b) modulo C(a,b), using p≡1 and 10^L≡1 modulo M. They exceed C(a,b). Thus no new pair contributes, and N(mp)=N(m).

## Increasing a count by exactly one

The only deep input for this step is James Maynard's [Dense clusters of primes in subsets](https://arxiv.org/abs/1405.2593), Theorem 3.4 (Compositio Mathematica 152, 2016, DOI 10.1112/S0010437X16007296). With m=2, ε=1/10 and y=x, it gives an integer k≥2 such that for every fixed admissible collection of k distinct affine linear forms with positive slopes and nonnegative constant terms, every sufficiently large dyadic interval [X,2X] of arguments contains an integer where two or more of the forms are prime. The coefficient bounds in Theorem 3.4 hold eventually because the coefficients are fixed.

Set R=k−1 and s_h=10^h−1 for h≥0. For h≥1 these are the h-digit strings of nines. Put m₀=lcm(s₁,…,s_R), and fix any positive multiple m of m₀.

Define L_i(t)=10^i(t+1)−1 for 0≤i≤R. Each form is primitive because gcd(10^i,10^i−1)=1. They are pairwise nonproportional because, in the variable t+1, the constant term is always −1 and the slopes are distinct. They are admissible at every prime q: the single choice t≡−1 mod q makes all forms equal to −1 modulo q.

For a prime value p_i=L_i(t)>m, the old divisor pairs contribute N(m), and pairs (p_i u,p_i v) are composite. We arrange that among the remaining mixed pairs the only possible primes are

 C(p_i,s_h)=10^h L_i(t)+s_h=L_{i+h}(t),qquad 1≤h≤R-i.

Every prescribed suffix s_h divides m. The filtering below uses *all* divisors u,v of the chosen m, including any not dividing m₀.

First, the pairs (p_i u,v) give fixed affine forms P=A L_i+v, A=u10^d(v). If P is proportional over the rationals to L_j, primitivity of L_j implies P=eL_j for a positive integer e. For e>1 it is automatically composite at sufficiently large t. For e=1 the leading coefficients give j>i and A=10^(j−i). Comparing constants then yields v=s_(j−i), whose length forces u=1. These are precisely the prescribed pairs. All nonproportional cases can be removed by CRT.

Second, we shall work with 10^L≤t<3·10^L and L sufficiently large. Then 10^(L+i)≤L_i(t)<4·10^(L+i). For every u,v|m the possible lengths of p_i v are exactly among L+i+d(v)+e with e=0 or 1. For a prime modulus q not dividing 10 and a decimal scale L divisible by q−1, the corresponding value C(u,p_i v) reduces modulo q to the fixed affine form

 Q_e(t)=u10^{i+d(v)+e}+vL_i(t).

This form is nonproportional to every L_j: in the variable t+1 its constant term is u10^(i+d(v)+e)−v>0, while every positive multiple of L_j has negative constant term. This includes both possible length offsets and every divisor pair.

For each of the finitely many unwanted nonproportional affine forms H(t)=A t+b, choose a distinct prime q>10, avoiding A and all nonzero resultants A s_j−10^j b. At the unique root of H modulo q, no L_j vanishes. The Chinese remainder theorem prescribes a single residue t=t₀ mod M′ for all those roots. Take 0≤t₀<M′ and use M′=1 if there are no constraints. The transformed forms L_i(t₀+M′s) remain admissible. At primes dividing M′ none vanishes; at every other prime the change of variable is bijective. Their coefficients are fixed for the chosen m.

Now choose L arbitrarily large, divisible by every q−1 used above. With X=ceil(10^L/M′), Maynard's theorem gives s in [X,2X] such that at least two of L_i(t₀+M′s) are prime. The resulting t lies in [10^L,3·10^L) for large L. All unwanted actual concatenations exceed their prescribed prime divisors, so they are composite.

Take i to be the penultimate index among the prime values of this tuple. Exactly one later value L_j(t) is prime. It is counted once, by the pair (p_i,s_(j−i)). The preceding classification rules out both unwanted primes and additional multiplicities. Therefore N(m p_i)=N(m)+1. The chosen primes p_i are arbitrarily large as L grows.

The same construction, taking the last prime index instead of the penultimate, proves the first assertion for arbitrary m without the progression prime number theorem. In that case the existing divisors need not contain the s_h: every mixed prime would have to be a later prime tuple member, and there is none.

Starting with m=m₀ and iterating the increment step realizes every n≥N(m₀). The first argument gives infinitely many inputs for each attained n. This proof supplies a finite residual interval and does not compute its endpoint or prove every smaller value is attained.
