# Positive lower relative density of primes with each exact number of decimal generators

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

## Reproducing the numerical inequality

Compile and run the two accompanying source files using the commands in the Python docstring. The trigonometric table uses rational alternating-series bounds and Machin's identity. Signed integer fixed-point arithmetic and verified integer upper square roots supply the mesh upper bounds. The file prints the exact integer numerator of the maximizing pair of separate suprema. All remaining arguments above are inequalities or applications of the cited analytic results. A clean GCC rebuild with undefined-behavior sanitization independently reproduced the integer numerator 884218099 at block h=52. The accompanying pinned-Lean file checks the base-100 carry identity, the generator transfer, disjointness of surviving shifts, the prefix isolation inequalities, and equality of the seed and prime generator counts once isolation holds. The prime local limit theorem and the complete density asymptotics are used in their published mathematical form. A full Lean disproof of the project statement remains outstanding.
