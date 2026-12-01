# Rational section obstruction for the A266215 surface

Let $m$ be a positive integer coprime to 15 and $c$ a nonzero rational number. There are **no** rational functions $X,Z\in\mathbb Q(t)$ satisfying

$$X(t)^3=Z(t)^2+(c t^m)^4+1.$$

This excludes identities with $y$ an arbitrary nonzero rational multiple of $t^m$, including all powers of two. It also excludes any rational linear-fractional change of the parameter in these identities. The result concerns identities in a rational function field. Individual integer fibers can still have solutions.

## Reduction to the exponent one

Write $E_n^+$ for $v^2=u^3+s^n+1$ over $\mathbb C(s)$. The geometric rank of $E_n^+$ depends only on $\gcd(n,360)$. The ranks for $n=4$ and $n=8$ are both six. Moreover the pullback of a group of sections under a power map is a primitive sublattice. These facts give equality with the pullback from $E_4^+$ for $n=4m$ whenever $\gcd(m,15)=1$. Indeed the gcd with 360 is then either 4 or 8, so the two groups have the same rank. This is also the explicit lattice identity in Theorem 2.5 and Table 1 of the source. [Sajad Salami and Arman Shamsi Zargar, Theorem 2.5 and Table 1, reporting results of Usui and Shioda](https://arxiv.org/html/2512.16578v1#S2.SS3).

For completeness there is no geometric torsion to add to that lattice calculation. At any simple zero of $s^n+1$ the curve has additive Kodaira reduction of type II in characteristic zero. The component group is trivial, the smooth special fiber is additive, and the formal group has no torsion. Alternatively, the source defines its lattice as the entire section group in §2.3.

Choose $\lambda\in\mathbb C$ with $\lambda^m=c$ and put $s=\lambda t$. A putative point yields $(-X(t),i Z(t))$ on $E_{4m}^+$, so its coordinates are rational functions of $s^m=c t^m$. As $X,Z$ originally had rational coefficients, they belong to $\mathbb Q(c t^m)$. One can see descent directly by writing a rational function of $c t^m$ as a coprime numerator and monic denominator and comparing coefficients after substitution. Thus a counterexample would already give rational functions $X(u),Z(u)$ with $X^3=Z^2+u^4+1$.

## The Galois action at exponent one

Suppose such $X,Z$ exist and let $P=(-X,iZ)$ on $E_4^+$. Put $F=\mathbb Q(i,\sqrt3)$ and take $a$ with $a^4=k=8\sqrt3-12$. This is the fourth-power radical in the six explicit generators in equation (4.3) of the source. In the real subfield $\mathbb Q(\sqrt3)$ the norm of $k$ is $-48$. Neither $k$ nor $-k$ can be a square there. A real element that becomes a square after adjoining $i$ is a square or a negative square in the real field, so $k$ is not a square in $F$. Thus $F(a)/F$ has degree four and contains the automorphism $\sigma(a)=-a$. For instance, as $i\in F$, the polynomial $T^4-k$ already splits in $F(a)$; if the degree were at most two its Galois group in the fourth roots of unity would fix $a^2$, contradicting nonsquareness of $k$.

On every generator in (4.3), the coefficient automorphism $\sigma$ has precisely the same action as the parameter substitution $u\mapsto -u$. For the two old generators both actions fix the sections. For each of the other four, the linear coefficient of its first coordinate is a constant in $F$ times $a$, the linear coefficient of its second coordinate is a constant times $a^3$, and the remaining coefficients belong to $F(a^2)$. This establishes the equality of the two group actions because the six displayed points generate the geometric Mordell–Weil lattice and it is torsion-free. [Explicit basis and Gram determinant, equations (4.3) and (4.4)](https://arxiv.org/html/2512.16578v1#S4).

The coefficients of $P$ lie in $\mathbb Q(i)$, hence $\sigma(P)=P$. It follows that $P(-u)=P(u)$. Its coordinates therefore descend to $\mathbb C(u^2)$. With $w=u^2$ this gives a section of $E_2^+:v^2=u_0^3+w^2+1$. The geometric sections of this surface are defined over $\mathbb Q(\zeta_3)(w)$ by Theorem 1.1(ii) of the source. Consequently an automorphism of the algebraic numbers fixing $\mathbb Q(\zeta_3)$ and sending $i$ to $-i$ both fixes $P$ and negates it. The two quadratic fields are distinct, so such an automorphism exists. We conclude that $2P=O$. A nonidentity point of order two would have second coordinate zero and would give a rational cube equal to $-(w^2+1)$. The latter has simple zeros and cannot be a cube in $\mathbb C(w)$. This proves the assertion. [Splitting field at exponent two, Theorem 1.1(ii)](https://arxiv.org/html/2512.16578v1#S1).

## No polynomial identity with any quadratic fourth-power coordinate

Suppose $X,Y,Z$ are rational polynomials satisfying the identity with $Y$ of degree two. After translating the parameter, write $Y(t)=c t^2+b$ with $c$ nonzero. Put $s=t^2$. The group of sections of $Z^2=X^3-((cs+b)^4+1)$ over $\mathbb Q(s)$ is trivial by the exponent-one theorem and the rational linear change $Y=cs+b$. The trace of the point $P(t)=(X(t),Z(t))$ from $\mathbb Q(t)$ to $\mathbb Q(s)$ must therefore be the identity. Consequently $P(-t)=-P(t)$, hence $Z$ is odd and $Z(0)=0$.

Writing $r=X(0)$ gives $r^3=b^4+1$. The rational point $(r,b^2)$ is on $v^2=u^3-1$, whose only affine rational point is $(1,0)$ by Euler's rank-zero result, with torsion of order two. Thus $b=0$, and the exponent-two theorem rules out the original identity. Combined with the exponent-one result, this establishes **no polynomial identity with any nonconstant $Y$ of degree at most two**, regardless of the degrees of $X$ and $Z$. [Darmon and Granville, §6.2, on Euler's result for $v^2=u^3-1$](https://www.math.mcgill.ca/darmon/pub/Articles/Research/12.Granville/pub12.pdf).

As a separate numerical check, PARI/GP 2.17.3 finds rank interval $[0,0]$ and trivial torsion on the specialization $Z^2=X^3-17$ at $y=2$. This already excludes any *polynomial* section with $y=t$, since evaluation has no pole. The Galois argument above also rules out rational functions that could have poles at the chosen specialization.

This deduction uses the geometric generators in the cited preprint and their field of definition. It has a written proof and is separate from the kernel-checked local and Gaussian-descent results in [CENSUS.md](CENSUS.md).
