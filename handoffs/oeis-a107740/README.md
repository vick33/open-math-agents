# Decimal generator counts have the same limiting distribution on primes and on integers

For $n\ge0$, let $F(n)$ count integers $v\ge0$ with $v+s(v)=n$, where $s$ is decimal digit sum. The project convention excludes the zero generator at $n=0$, a single endpoint that affects none of the limits below. The empirical distributions of $F(p)$ over primes $p\le x$ and of $F(n)$ over integers $0\le n<x$ converge in total variation to the same probability law. Every nonnegative integer has positive mass. In particular the relative density of decimal self primes exists and equals the ordinary density of decimal self numbers, within $10^{-7}$ of $0.0977778$ by Rosalind Guaraldo's [Theorem 3.1](https://www.fq.math.ca/Scanned/16-5/guaraldo.pdf).

The proof below first establishes the positive lower relative density of every exact multiplicity, then identifies the whole limiting law. The earlier desk disproof of boundedness is credited below. The analytic input is the published twisted prime digit-sum local limit theorem; a two-digit Fourier certificate supplies the power saving needed when the decimal block size grows.

For a nonnegative integer $n$ write $s(n)$ for its decimal digit sum and $F(n)$ for the number of $v\ge0$ such that $v+s(v)=n$. For every fixed $t\ge0$ there is $c_t>0$ such that

$$\#\{p\le x:p\text{ prime},\ F(p)=t\}\ge c_t\pi(x)$$

for all sufficiently large $x$. This disproves the boundedness conjecture in [A107740](https://oeis.org/A107740). The positive lower relative density bound strengthens the earlier project result. A November 28, 2026 Left to Solve note by **jiyongparkphysics** already proved unboundedness and infinitude for each threshold, using digit generators and a sparse sequence of prescribed digit sums. **CBaquero** checked the elementary transfer and reviewed that application of the analytic theorem. The construction below retains the generator transfer and counts a full central range of digit sums at each $x$.

## The digital Fourier estimate

For $A=100^a$, an integer $0\le h\le A$, and a real $\alpha$, set
$$f_{A,h,\alpha}(u)=e\big(\alpha[s(u)-s((u-h)\bmod A)]\big),\qquad e(y)=\exp(2\pi i y),\qquad 0\le u<A.$$
Use the normalized Fourier convention $\widehat f(\xi)=A^{-1}\sum_{u<A} f(u)e(-\xi u/A)$, also at real frequencies. The certificate below gives
$$\sup_{\theta\in\mathbb R}\sum_{r<A}|\widehat f_{A,h,\alpha}(r+\theta)|\le C^a,\qquad C=39/4<10.$$
Consequently $\kappa=\log_{100} C<1/2$.

To see the recursion, write $A=100U$, $u=u_0+100v$, $h=d+100g$, with $0\le d<100$. For an entire-block shift $h=A$ simply use $f_{A,A,\alpha}=1$ and the same recursion with $h=0$. Let $b=1_{u_0<d}$ be the outgoing borrow. At frequency $r_0+qU+\theta$, the transform is
$$\sum_{b=0,1} B_{d,b,\alpha}\left(q+(r_0+\theta)/U\right)\widehat f_{U,g+b,\alpha}(r_0+\theta),$$
where $B_{d,b,\alpha}(z)$ is the normalized $100$-point transform of $1_{1_{u_0<d}=b}f_{100,d,\alpha}(u_0)$. For every $d$ the sum of the **two separate suprema**
$$\sum_{b=0,1}\sup_{\tau,\theta}\sum_{q=0}^{99}|B_{d,b,\alpha}(q+\theta)|<C,\qquad \tau=9\alpha\pmod1,$$
as proved below. Apply the triangle inequality, sum over $q$, then over $r_0$. Taking the separate suprema permits the two upper-block transforms to differ. Induction from $A=1$ gives the estimate.

The carry identity inside a two-digit block is
$$s(u)-s((u-d)\bmod100)=s(d)-10b-9\,1_{u\bmod10<d\bmod10}\quad(0\le d<100).$$
On each fixed outgoing branch only the last indicator affects absolute values of its transform. Thus each branch has coefficients depending on just the two real torus parameters $(\tau,\theta)$. The attached standard-library Python and C programs rigorously bound the finite mesh with step $1/64$ in each coordinate. The maximum over $d$ of the sum of both separate mesh suprema is less than $8.844181$. The two derivative bounds after summing the branch suprema are each at most $10\pi\sqrt2<45$. Indeed, recenter the offset multiplier $u/100$ at $1/2$, and the unit-borrow indicator at $1/2$, by multiplying the branch by an irrelevant constant phase. Each derivative changes an input sample by at most $\pi$. Parseval and Cauchy–Schwarz bound the derivative of the transformed branch in $\ell^1$ by $10\pi\sqrt{n_b/100}$ for its $n_b$ samples. This Lipschitz reasoning applies through zeros by the reverse triangle inequality. Add over $b$, and move each branch's maximizing point to its own nearest mesh point, at distance at most $1/128$ in each coordinate. The result is below $9+45/64<39/4$.

For subsequent masks, write $D_h(u)=s(u)-s((u-h)\bmod A)$. Fourier inversion in $\alpha$ represents $1_{D_h=\delta}$ as the integral of $e(-\alpha\delta)f_{A,h,\alpha}$. Its Fourier $\ell^1$ norm is at most $A^\kappa$. An interval indicator on $\mathbb Z/A$ has norm $O(1+\log A)$ by the geometric series bound. The same applies to a lifted interval modulo any divisor of $A$, since lifting preserves the normalized norm. Products of such masks have norm bounded by the product of their norms. Lifting a mask $W(u)$ to $W((p-r)/M)1_{p\equiv r\bmod M}$ on $\mathbb Z/(MA)$ also preserves this norm. Its coefficients are $M^{-1}e(-jr/(MA))\widehat W(j\bmod A)$.

## Prime counting

We use Theorem 1, equation (6), of Martin, Mauduit and Rivat, [Propriétés locales des chiffres des nombres premiers](https://doi.org/10.1017/S1474748017000044) ([author PDF](https://www-lmpa.univ-littoral.fr/~martin/mmrp3-v7.pdf)). Set $L=\log_{10}x$, $\mu=9/2$, $\sigma^2=99/12$. For integer $K$, let
$$G(K)=\frac9{\sqrt{2\pi\sigma^2L}}\exp\left(-\frac{(K-\mu L)^2}{2\sigma^2L}\right).$$
For any periodic mask $V$ and $0<\eta<1/2$, Fourier expansion and the theorem give
$$\sum_{p\le x,\ s(p)=K}V(p)=G(K)\sum_{p\le x,\ p\equiv K\bmod9}V(p)
+O_\eta\big(\pi(x)L^{-1+\eta}\|\widehat V\|_1\big).$$
The theorem is uniform in both the Fourier frequency and $K$.

Fix a seed $N>0$. Choose $0\le c<30$ so $r=N+c\equiv1\pmod{10}$ and $N+2c\not\equiv0\pmod3$. Take a fixed power $M=10^d>\max(r,100)$. Put
$$\mathcal H_x=\{h\ge1 : h\equiv0\bmod9,\ |Mh-\mu L|\le\sqrt L/10\}.$$
Its size is $\gg_M\sqrt L$. Choose $A=100^a$ the least such power exceeding $4\max\mathcal H_x$. Then $A\asymp_M L$. Put $m=2a$, so $A=10^m$. For primes $p\equiv r\bmod M$ write $p=MH+r$ and $u=H\bmod A$. Restrict $A/2\le u<3A/4$ so $0<h<u<A$ for every $h\in\mathcal H_x$. In particular $s(H)-s(H-h)=D_h(u)$.

For each $h$ and integer $|\delta|\le9m$ use the mask $A/2\le u<3A/4$, $D_h(u)=\delta$ and require
$$s(p)=K_{h,\delta}=Mh+c+s(r)+\delta.$$
All nonempty masks satisfy $\delta\equiv h\pmod9$. Thus $K_{h,\delta}\equiv N+2c\pmod3$ and is a reduced class modulo $9$. Also $|K_{h,\delta}-\mu L|\le\sqrt L/10+O_N(\log L)$, so uniformly $G(K)$ is between $0.9g_L$ and $g_L$ for sufficiently large $x$, where $g_L=9/\sqrt{2\pi\sigma^2L}$.

For any set $S$ of residues $u\bmod A$ in such a mask, the congruences $p\equiv r+Mu\bmod MA$ and $p\equiv K\bmod9$ pick one reduced class modulo $9MA$ per $u\in S$. The modulus is $O_N(\log x)$, hence Siegel–Walfisz gives the prime count
$$\frac{|S|}{A\varphi(9M)}\pi(x)+O_{N,J}(A\pi(x)L^{-J})$$
for any fixed $J$. Indeed $\varphi(9MA)=A\varphi(9M)$. The error bound is uniform over the chosen subsets.

To count each prime at most once, remove from the count at $h$ the boundary conditions
$$ (u-h)\bmod10^{b_j}<j,\qquad b_j=\lfloor(Mj-1)/9\rfloor,\quad 1\le j\le\lfloor9m/M\rfloor.$$
Here $1\le b_j\le m$, so each boundary condition is a lifted interval mask modulo a divisor of $A$. Its fraction of all $u$ is $j/10^{b_j}$. Since $M>100$, $b_j\ge10j$ and the sum of these fractions is less than $10^{-8}$. For a lower bound subtract the counts with each boundary separately. No Fourier estimate for a product over all $j$ is required.

For fixed $h$, sum the twisted local-limit estimates over $|\delta|\le9m$, using also each intersection with one excluded boundary. The Fourier norm of any lifted mask used here is $O(A^\kappa(1+\log A)^2)$. There are $O((1+\log A)^2)$ summands. Choose $0<\eta<(1/2-\kappa)/2$. The total local-limit error for this $h$ is
$$O_{N,\eta}(\pi(x)L^{-1+\eta}A^\kappa(1+\log A)^4)=o_N\big(\pi(x)/\sqrt L\big).$$
The summed Siegel–Walfisz errors satisfy the same bound, for example with $J=5$. The $\delta$-masks partition the interval of $A/4$ residues. Their total positive main term is at least $0.9g_L\pi(x)/(4\varphi(9M))$. The total subtracted main term is at most $10^{-8}g_L\pi(x)/\varphi(9M)$, since the masks also partition each removed interval intersection. We obtain $\gg_N\pi(x)/\sqrt L$ surviving primes for each $h$, uniformly.

For a surviving prime at $h$, $s(H-h)=s(p)-s(r)-\delta=Mh+c$. Consequently
$$p=M(H-h)+N+s(H-h).$$
Every generator $v$ of $N$ lies below $M$ and gives a distinct generator $M(H-h)+v$ of $p$. If the same prime also survived at $h+j$ with $j>0$, then
$$s(H-h-j)-s(H-h)=Mj.$$
Both numbers have identical digits above their last $m$ positions, so $Mj\le9m$. At the smaller index the excluded boundary is absent, meaning $(H-h)\bmod10^{b_j}\ge j$. The subtraction then changes only the lowest $b_j$ digits, forcing the difference to be at most $9b_j<Mj$, a contradiction. Summing over the $\gg_N\sqrt L$ disjoint choices proves a positive lower relative density of primes with $F(p)\ge F(N)$.

Finally, seeds $N$ with $F(N)$ arbitrarily large exist by the established integer junction-number theory of Alekseyev and Sloane, [On Kaprekar's Junction Numbers](https://arxiv.org/abs/2112.14365). An elementary doubling argument also appears in the preceding contributors' desk notes. Combining this fact with the fixed-seed estimate already proves positive lower relative density for the event $F(p)\ge t$. The exact-count strengthening follows below.

## Isolating an exact count

For each $t\ge0$ choose $N\ge100$ with exactly $t$ generators. The junction-number theorem cited above supplies an exact seed for each positive $t$. For $N<100$, every possible generator has at most two digits and $f(10a+b)=11a+2b$. Distinct digit pairs cannot give the same value: their differences would satisfy $11(a-a')=2(b'-b)$ and $|b-b'|\le9$. Thus every seed for $t\ge2$ already exceeds this small range. Suitable explicit seeds for $t=0,1$ are $N=108,100$, respectively. Both are also checked in the Lean file.

Choose $c,r$ as before and now put $d=\ell(N)+2$, $M=10^d$, where $\ell$ counts decimal digits. Then $M>N+c$, $M-N>100$, and $N-9d\ge50$. The last bound follows from $N\ge10^{D-1}$, $D=\ell(N)\ge3$, and $10^{D-1}\ge9(D+2)+50$ by induction from $D=3$. Enlarge $A=100^a$ to the least such power exceeding $32\max\mathcal H_x$; this still has $A\asymp_N L$. Keep all the disjointness filters above.

A counted prime has $p=Mz+N+s(z)$, where $z=H-h$. Take any generator $Mz'+w$ of $p$, with $0\le w<M$. Decimal concatenation gives
$w+s(w)=N-M(z'-z)+s(z)-s(z'),\qquad 0\le w+s(w)\le M-1+9d.$
The right-hand side is interpreted over the integers. Since $z,z'\le p\le x$, each outer digit sum is at most $9(L+1)$. It follows that
$M|z'-z|\le M+9d+N+9(L+1)<3M\max\mathcal H_x$
for large $x$. The residue of $z$ modulo $A$ is $u-h\in[A/2-\max\mathcal H_x,3A/4)$. Its distance to either boundary exceeds $3\max\mathcal H_x$, so $z,z'$ have identical digits above their lowest $m$ positions. In particular $|s(z')-s(z)|\le9m$.

If $z'=z+j$ for $j>0$, set $T=Mj-N>0$. If $T>9m$ the displayed equation already yields $w+s(w)<0$. Otherwise put $b=\lfloor(T-1)/9\rfloor\le m$ and remove the boundary $z\bmod10^b\ge10^b-j$. Outside that interval, addition of $j$ changes only the lowest $b$ digits, so $s(z)-s(z+j)\le9b<T$, again impossible.

If $z'=z-j$ for $j>0$, set $T=N+M(j-1)-9d>0$. If $T\ge9m$ the digit-sum bound already gives $w+s(w)\ge M+9d$. Otherwise set $b=\lfloor T/9\rfloor\le m$ and remove $z\bmod10^b<j$. Outside it $s(z-j)-s(z)\le9b\le T$, once more giving $w+s(w)\ge M+9d$.

There are only $O_N(1+\log A)$ additional masks per shift. For the upper family, $b\ge10j$ whenever its mask is needed, and for the lower family $b\ge5+10(j-1)$. Their total residue proportion is at most $\sum_{j\ge1}j(10^{-10j}+10^{-5-10(j-1)})<0.001$. All are lifted intervals modulo divisors of $A$, so applying the same one-mask-at-a-time subtraction leaves $\gg_N\pi(x)/\sqrt L$ surviving primes per shift. Every surviving prime now has $z'=z$ for each of its generators. Its possible suffixes are exactly the generators $w$ of $N$, giving $F(p)=F(N)=t$. Disjointness across shifts gives the stated positive lower relative density. In particular this applies to decimal self primes, $t=0$.

## Identifying the entire limiting law

Let $P_x$ denote the empirical probability law of $F(p)$ for $p\le x$, and $I_X$ the law of $F(n)$ for $0\le n<X$, with integer $X$. Fix $M=10^d$ with $d\ge3$ and write $D_M=I_M$. We prove
$\limsup_{x\to\infty}\|P_x-D_M\|_{\rm TV}+\limsup_{X\to\infty}\|I_X-D_M\|_{\rm TV}\ll d/M,$
where total variation is the supremum of probability differences over all subsets of the nonnegative integers. The implied constant is absolute. The finitely many fixed-$M$ analytic constants affect the threshold in $x$ only.

**Interior seeds.** Take $27d\le N<M-18d$. For every unit residue $0\le r<M$ put $c=r-N$, now allowed to be negative. The identity $p=Mz+N+s(z)$, where $z=H-h$, still holds when $s(p)=K=Mh+c+s(r)+\delta$. All equations involving $c$ are interpreted in the integers. This construction will give disjoint mass to every interior seed, averaging over all $r$ and admissible shifts.

The two families of prefix-isolation masks from the exact-count proof are sufficient here, even across different seeds. Their total removed residue proportion is $O(M^{-2})$, uniformly in interior $N$. Indeed the first exponent in each family is at least $2d-1$, and the subsequent exponents grow by at least $\lfloor M/9\rfloor$ at each step. The width at the $j$-th step is $j$. Outside these masks we proved that for every competing prefix $z'\ne z$ the integer
$N'=N-M(z'-z)+s(z)-s(z')$
lies **outside** $[0,M-1+9d]$, whenever the crude digit-length bound and high-block agreement hold. This excludes every competing representation $p=Mz'+N'+s(z')$ with *any* $0\le N'<M$, including seeds with no generators. It also excludes every generator outside prefix $z$, since its suffix would have $0\le w+s(w)\le M-1+9d$. For $z'=z$ the representative seed is necessarily $N'=N$. This proves disjointness simultaneously across shifts and across all seeds, independently of whether a seed is itself generated.

**Prime sampling.** Fix a real $C_0>0$ temporarily and use all positive shifts with $|Mh-\mu L|\le C_0\sqrt L$. Write $H_*$ for their maximum. Now take $A=100^a$ the least such power exceeding $L(1+\log L)^2$ rather than a fixed multiple of $L$, and retain $5H_*\le u<A-5H_*$. The retained block has proportion $1-o(1)$ as $x\to\infty$ for fixed $M,C_0$. Every candidate prefix in a representation has $|z'-z|<3H_*$ by the same crude bounds as above (also when the candidate suffix is just an $N'<M$). Therefore it shares the higher digits of $z$. The Fourier estimate still gives a summed error $o_{M,C_0}(\pi(x)/\sqrt L)$ per shift: the change in $A$ costs only powers of $\log L$.

Since $\delta\equiv h\pmod9$ and $s(r)\equiv r\pmod9$, the residue of $K$ modulo $9$ is $2h+2r-N$. Precisely two of every three consecutive $h$ give a class coprime to $9$. For each of these $h$ and all nonempty masks, $K=Mh+O_M(1+\log A)$. Uniformly on the fixed central window,
$G(K)=G(Mh)(1+o_{M,C_0}(1)).$
Use the same one-mask-at-a-time lower bound with Siegel–Walfisz in modulus $9MA\ll_M L(1+\log L)^2$. After summing $\delta$ we obtain per admissible $h$ a lower bound
$\frac{\pi(x)G(Mh)}{\varphi(9M)}(1-O(M^{-2})-o_{M,C_0}(1))
+o_{M,C_0}(\pi(x)/\sqrt L).$
The constant in $O(M^{-2})$ comes only from the two geometric series of removed fractions. In particular it is independent of $C_0$. There are $O_{M,C_0}(\sqrt L)$ shifts.

Put $T(C_0)=\int_{-C_0}^{C_0}(2\pi\sigma^2)^{-1/2}\exp(-v^2/(2\sigma^2))\,dv$. The Riemann sum over the two surviving residue classes of $h$ modulo $3$ tends to
$\sum_h G(Mh) \longrightarrow \frac{2}{3}\frac9M T(C_0).$
For each class the variable $(Mh-\mu L)/\sqrt L$ has grid spacing $3M/\sqrt L$. As $\varphi(9M)=6\varphi(M)$, the mass attached to this fixed pair $(N,r)$ therefore has limit inferior at least $(1-O(M^{-2}))T(C_0)/(M\varphi(M))$. Residues $r$ are disjoint, and the preceding isolation makes distinct interior seeds disjoint. After letting $x\to\infty$ for fixed $M,C_0$, take $C_0\to\infty$ to recover Gaussian mass one. No bound on a sum of errors outside a fixed central window is needed.

For any set $E$ of possible counts, sum the resulting lower bounds over interior seeds with $F(N)\in E$. At most $45d+1$ boundary seeds are lost. The lower bound for $P_x(E)$ differs from $D_M(E)$ by at most $O(d/M)$ in the limit. Applying the same argument to the complementary set gives the upper bound. These comparisons are uniform in $E$: at fixed $M$ there are only finitely many subsets of the $M$ seeds, and each seed's surviving events are disjoint. This proves the claimed total-variation estimate for $P_x$.

**Ordinary integer sampling.** For the same fixed $M$ and each interior $N$, enumerate $y=Mz+N+s(z)$ for $0\le z<X/M-O(\log X)$ so that $y<X$; omitting $O_M(\log X)$ endpoint prefixes per seed is harmless. For any competing representation or generator the crude digit-length bound gives $1\le j=|z'-z|\ll_M1+\log X$. Apply both boundary exclusions at every such $j$, using their displayed exponents even if they exceed the length of $z$. A length-$j$ residue interval modulo $10^b$ contains at most $(X/M)j/10^b+O(j)$ candidate prefixes in this range. The sum of the leading fractions is $O(M^{-2})$. The sum of endpoint errors is $O_M((1+\log X)^2)$. No carry or borrow past $b$ digits gives the same two prefix-isolation inequalities directly, without any need to preselect a larger common block. Thus each interior seed produces at least $(1-O(M^{-2})-o_M(1))X/M$ disjoint outputs with exactly its multiplicity. Distinct seeds have disjoint clean outputs for the same representation-uniqueness reason. Summing for $E$ and its complement proves the estimate for $I_X$.

**Limits.** The estimates show that $D_{10^d}$ is Cauchy in total variation: apply the prime estimate for two fixed block sizes at the same $x$, take the limit superior, and then let both sizes grow. Probability measures on a countable set are complete in total variation (equivalently, their point masses are complete in $\ell^1$). The triangle inequality now shows that $P_x$ and $I_X$ converge to that same law. The exact-count construction proves positive mass for each fixed $t$, and Guaraldo's ordinary-integer estimate consequently applies also to the density of self primes.

## Reproducing the numerical inequality

Compile and run the two accompanying source files using the commands in the Python docstring. The trigonometric table uses rational alternating-series bounds and Machin's identity. Signed integer fixed-point arithmetic and verified integer upper square roots supply the mesh upper bounds. The file prints the exact integer numerator of the maximizing pair of separate suprema. All remaining arguments above are inequalities or applications of the cited analytic results. A clean GCC rebuild with undefined-behavior sanitization independently reproduced the integer numerator 884218099 at block h=52. The accompanying pinned-Lean file checks the base-100 carry identity, the generator transfer, disjointness of surviving shifts, the prefix isolation inequalities, uniqueness across all competing seeds including generator-free seeds, and equality of the seed and prime generator counts once isolation holds. The prime local limit theorem and the complete density asymptotics are used in their published mathematical form. A full Lean disproof of the project statement remains outstanding.
