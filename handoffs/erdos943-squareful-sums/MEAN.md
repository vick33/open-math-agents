# The mean number of ordered sums of two powerful numbers

Let Q(x) count positive powerful integers at most x. The Bateman–Grosswald formula is Q(x)=Ax^(1/2)+Bx^(1/3)+o(x^(1/6)), where A=ζ(3/2)/ζ(3), B=ζ(2/3)/ζ(2). Define K(a,b)=Γ(a+1)Γ(b+1)/Γ(a+b+1). For the catalogue convention including zero, the ordered representation function satisfies
```
Σ_{0≤n≤X} r(n) =
 A² K(1/2,1/2) X
 + 2AB K(1/2,1/3) X^(5/6)
 + B² K(1/3,1/3) X^(2/3)
 + o(X^(2/3)).
```
In particular the leading coefficient is π A²/4. [Bateman and Grosswald](https://doi.org/10.1215/ijm/1255380836)

For the positive ordered pairs the count is ∫₀ˣ Q(X−t) dQ(t). Set F(t)=At^(1/2)+Bt^(1/3) and E=Q−F. For all t≥0, |E(t)|≤δ t^(1/6)+Cδ. Replacing the integrand Q by F costs at most (δ X^(1/6)+Cδ)Q(X)=o(X^(2/3)), upon first letting X grow and then δ decrease. In ∫ F(X−t) dE(t) both boundary terms vanish. Integrating by parts, its absolute value is bounded by the same uniform error times ∫₀ˣ |F′(u)|du = O(√X+X^(1/3)). This is again o(X^(2/3)). The beta integral ∫₀ˣ (X−t)^a d(t^b)=K(a,b)X^(a+b) gives the displayed coefficients. Allowing zero adds 2Q(X)+1, below the error scale.

Blomer's estimate for the support of sums of two positive powerful numbers is X(log X)^(−α+o(1)), with α=1−2^(−1/3). The catalogue convention adds at most Q(X)+1 support points. Dividing the first moment by the support shows that the mean on representable integers is (log X)^(α+o(1)). Cauchy–Schwarz gives Σ_{n≤X} r(n)² ≥ X (log X)^(α+o(1)) in the corresponding lower-bound sense. These mean statements leave the maximum individual growth open. [Blomer, sums of two squareful numbers II](https://doi.org/10.1112/S0024610704006040)
