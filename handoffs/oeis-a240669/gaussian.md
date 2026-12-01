# A Gaussian law independent of the finite digital residues

Fix a nonnegative integer $a$, a positive integer $d$, distinct primes $p$, and a common prime digit base $q$. Write $E_p(n)=v_p((a+dn)!)$. For $n$ chosen uniformly from $0\le n<X$, put
\[
Y_p(n)=\frac{s_q(E_p(n))-\tfrac{q-1}{2}\log_q X}
{\sqrt{(q^2-1)\log_q X/12}},\qquad h_p=(p-1)/q^{v_q(p-1)} .
\]
Then the joint vector $Y$ converges in law to a centered Gaussian with correlation matrix
\[
 R_{p,\ell}=\frac{\gcd(h_p,h_\ell)^2}{h_p h_\ell}.
\]
It also converges to this same Gaussian conditional on any compatible fixed pattern of valuation and digit-sum residues in the uniform-density appendix. The primes and digital bases in the pattern may be chosen separately from those in the Gaussian coordinates. The Gaussian law is for the initial interval in the fixed progression. A translated-interval assertion is used only for the finite residue pattern.

Let $L=\operatorname{lcm}_p(p-1)$ and split $n=Lz+c$, $0\le c<L$. By Legendre's identity,
\[
 E_p(Lz+c)=A_p z+O(\log(X+2)),\qquad A_p=dL/(p-1).
\]
The bound is uniform for $z$ in the indicated range because $s_p(a+dn)\ll\log(X+2)$. Put $B=\lceil\log(X+2)\rceil$ and split each $z$-range into consecutive blocks of $B$ terms. On a block beginning at $z_0$, every $E_p(Lz+c)$ and every $A_p z$ differ from $A_p z_0$ by at most $C B$, with a constant fixed for the problem. Choose a power $Q=q^k$ between $B^6$ and $qB^6$. Call the block exceptional if for some $p$ its center $A_p z_0$ lies within $C B$ of a multiple of $Q$. Every $z$ in an exceptional block then has $A_p z$ within $2CB$ of a multiple of $Q$ for at least one $p$. Counts over complete periods of the linear progression modulo $Q$, and at most one final period, show that the exceptional fraction is $O(B/Q+Q/X)$, with constants allowed to depend on the progression and primes. A final incomplete block costs $O(B/X)$.

On every good block all higher base-$q$ digits agree between $E_p(Lz+c)$, $A_p z$ and $A_p z_0$. Their digit sums differ by at most $(q-1)k=O(\log\log X)$. After normalization this is $o(1)$. In fact the replacement error between $s_q(E_p)$ and $s_q(A_p z)$ has mean square $O((\log\log X)^2)$: on exceptional indices the crude bound is $O(\log X)$ and their fraction is $O(B^{-5}+Q/X)$. This also transfers the leading covariance asymptotic.

Now $s_q(A_p z)=s_q(A_p' z)$ for $A'_p=A_p/q^{v_q(A_p)}$. Theorem 1 of Drmota and Krattenthaler gives the multivariate central limit theorem and covariance for these coprime-to-$q$ multipliers; repeated multipliers are handled by repeating the corresponding coordinate. The ranges have length $X/L+O(1)$ and $\log_q(X/L)=\log_q X+O(1)$. The correlation there is $\gcd(A_p',A_\ell')^2/(A_p'A_\ell')$. Since $A_p'=D/h_p$ with the common $D=(dL)/q^{v_q(dL)}$, this equals the displayed $R_{p,\ell}$. The finite mixture over $c$ leaves the law unchanged. [Drmota and Krattenthaler, Theorem 1](https://arxiv.org/abs/1803.02178)

Finally fix any compatible residue event of limiting probability $\pi>0$. On a complete good block replace $Y$ by its constant approximation at $z_0$. The residue theorem for translated intervals in the progression $a+dc+dLz$ says that the event has proportion $\pi+o(1)$ on every such block, with the error uniform in $z_0$ since $B\to\infty$. Against any bounded Lipschitz test function of $Y$, replacing the event by its probability thus has total error $o(1)$, including the exceptional indices. Bounded Lipschitz tests determine weak convergence, including singular Gaussian limits. Taking the test equal to one gives the unconditioned event frequency; division by $\pi$ gives the conditional Gaussian.

For example, in base two the coordinates for $p=2,3,5,17$ have the same normalized Gaussian limit coordinate, although the four binary digit-sum parities are independent fair bits. Conditioning on any one of the sixteen bit patterns preserves that same Gaussian.