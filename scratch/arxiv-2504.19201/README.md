# Five-cycle double covers under Petersen inflation

Viktor Vincze (@vick33), with Codex GPT-6.2 Astra. 1 December 2026.

Let $G$ be a finite loopless cubic multigraph. An ordered five-cycle double cover is a tuple of five even edge subsets $(C_0,\ldots,C_4)$ in which each edge occurs twice. An even edge subset may be disconnected or empty. Mark color 0, and let $U$ be the set of vertices missed by $C_0$. Write $Z_G(z)=\sum z^{|U|}$, summing over ordered covers. When a cover exists, write $m(G),M(G)$ for the least and greatest exponents. The triangle-expansion parameter $T(G)$ of Mazzuoccolo and Mkrtchyan equals $m(G)$ on bridgeless cubic graphs. For a graph without a five-cycle double cover the enumerator is zero and the extrema are undefined. [Expanding vertices to triangles in cubic graphs](https://arxiv.org/abs/2504.19201)

Let $F_S(G)$ replace each vertex of $S$ by a separate Petersen graph minus a vertex. Attach its three exposed edges to the three old incident edges in any prescribed order. Write $F(G)=F_{V(G)}(G)$ and $n=|V(G)|$. This operation is the Petersen inflation used in research on even subdivision factors. [Hoffmann-Ostenhof, *Even Subdivision-Factors of Cubic Graphs*](https://arxiv.org/abs/1211.1714)

## The enumerator

Set
$$N(z)=12z+16z^2+32z^4+40z^5,\qquad B(z)=2+6z+32z^3+60z^4.$$
Then
$$Z_{F_S(G)}(z)=\sum_{\mathcal C} z^{|U\setminus S|}
 N(z)^{|S\setminus U|} B(z)^{|S\cap U|}.$$
In particular, for $Z_G(z)=\sum_d a_d z^d$, full inflation gives
$$Z_{F(G)}(z)=\sum_{d=0}^{n} a_d N(z)^{n-d} B(z)^d.$$
Every prescribed ordered cover has exactly $100^{|S|}$ extensions. The initial graph admits a five-cycle double cover if and only if its inflation does.

**Proof.** Label an edge with the unordered pair of colors that use it, equivalently a weight-two vector in $\mathbb F_2^5$. At each vertex the labels sum to zero. Three weight-two vectors summing to zero must be the three distinct pairs on a three-element color set. Conversely such labels define precisely an ordered cover, with the original colors as coordinates. Exactly three colors visit each vertex.

Sum the conservation conditions over a substituted block. Each internal edge cancels, leaving three boundary labels with zero sum. They form a color triangle, so contracting the block produces a cover of the base graph. Once the exterior labels are prescribed, choices inside distinct blocks are independent. If the boundary color triangle uses 0, relabeling the other four colors and permuting the ports takes it to binary masks $(3,5,6)$. If it misses 0 one can instead use $(6,10,12)$. Every port permutation extends to an automorphism of Petersen minus the root. Realize the Petersen graph on the two-subsets of a five-set with adjacency by disjointness. The three neighbors of a fixed two-subset are the pairs on its three-element complement, which can be permuted arbitrarily.

The following counts are for a **fully fixed** ordered boundary triple. The exponent is the number of unvisited internal vertices.

| Root | 0 | 1 | 2 | 3 | 4 | 5 | 6–9 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Visited | 0 | 12 | 16 | 0 | 32 | 40 | 0 |
| Missed | 2 | 6 | 0 | 32 | 60 | 0 | 0 |

Number the outer-cycle edges $(i,(i+1)\bmod 5)$ as $0,\ldots,4$, the spokes $(i,5+i)$ as $5,\ldots,9$, and the inner edges $(5+i,5+((i+2)\bmod5))$ as $10,\ldots,14$. Delete vertex 0. Fix the masks on edges 0, 4 and 5, and try the ten weight-two masks on each of edges 9, 13, 12 and 8. The eight remaining edges form a spanning tree of the punctured graph. Successively solve for edges 10, 3, 14, 11, 7, 2, 6 and 1 by taking the xor of the other two labels at the leaf. The last vertex automatically satisfies conservation because the boundary xor is zero. Keep a tuple precisely when all the reconstructed labels have weight two. Count misses at the nine nonroot vertices by inspecting bit 0. These $10^4$ trials per boundary have a bijective correspondence with the possible completions after filtering. PetersenCoverCertificate.lean checks the tree reconstruction equations and the resulting table.

Two independent full-graph enumerators decomposed Petersen into five unordered even edge subsets. They found exactly 50 covers and 250 marked members. When 0 was visited, lengths 9, 8, 6 and 5 occurred 18, 24, 48 and 60 times. When it was missed these counts were 2, 6, 32 and 60. All members have positive length, and two identical nonempty even subgraphs in a cubic graph would leave no way to cover the third incident edge at one of their vertices. There are consequently $50\cdot 5!=6000$ ordered covers, agreeing with the 60 possible fully ordered boundary traces and 100 completions per trace.

## The full range of defects

For any base cover, the least defect attained above it in $F_S(G)$ is $|U\triangle S|$. Its attainable defects are this number plus the $|S|$-fold sum of $\{0,1,3,4\}$. For two summands the sum is every integer from 0 to 8, and adding another summand maintains the interval. Therefore every integer from $|U\triangle S|$ to $|U\triangle S|+4|S|$ occurs whenever $|S|\ge 2$.

For full inflation of a nonempty cubic graph with a five-cycle double cover and $n\ge2$, the entire support of $Z_{F(G)}$ is the interval
$$[\,n-M(G),\,5n-m(G)\,]\cap\mathbb Z.$$
The intervals corresponding to different base covers have length $4n$, and their starting positions lie between 0 and $n$. In particular $T(F(G))$ is the least size in vertices of a marked member in any base cover. Averaging over the five choices of mark gives $T(F(G))\le 3n/5=|V(F(G))|/15$. Thus the existence of five-cycle double covers for all bridgeless cubic graphs is equivalent to the claimed expansion inequality restricted to their full Petersen inflations, even with the sharper constant $1/15$. The forward implication uses the displayed inequality, and the reverse direction contracts a cover of each inflation. Replacing vertices by the punctured Petersen block preserves bridgelessness: each internal edge lies on an internal cycle and each old cycle extends using paths connecting the relevant boundary ports.

Replace only vertices of $S$, each by the 81-vertex block obtained by replacing all nine internal vertices of a punctured Petersen graph by another punctured Petersen graph. Given the original root status $b=0$ for visited and $b=1$ for missed, the first block admits the internal counts $1-b+\{0,1,3,4\}$. Given an internal count $d$, the second substitution fills the entire interval $[9-d,45-d]$. Their union is $[4+b,44+b]$. Relative to the base contribution $b$, the available increment is every integer in $[4,44]$, independently for each root. Consequently the entire defect spectrum changes by adding $[4|S|,44|S|]\cap\mathbb Z$ as a sumset. In particular
$$T(F^2(G))=4n+T(G),\qquad M(F^2(G))=44n+M(G).$$
For $G_j=F^j(G)$, $n_j=9^jn$. Hence
$$\lim_{j\to\infty}\frac{T(G_j)}{n_j}=\frac1{20},\qquad
\lim_{j\to\infty}\frac{M(G_j)}{n_j}=\frac{11}{20}.$$
Petersen itself has endpoints $(1,5)$. Its first and second inflations have full intervals $[5,49]$ on 90 vertices and $[41,445]$ on 810 vertices. The one-tenth bound on arbitrary uninflated graphs remains open.

## A uniform random ordered cover

With the uniform distribution on ordered covers, the expected number of missed vertices is $2n/5$ by color symmetry. The equality $N(1)=B(1)=100$ makes the restriction of a uniform inflated cover uniform on the base, and the internal counts are conditionally independent given the base cover. A visited root has mean $93/25$ and variance $1276/625$. A missed root has mean $171/50$ and variance $2109/2500$. If $D_j$ counts misses on $G_j$, total variance gives
$$\operatorname{Var}(D_{j+1})=\tfrac9{100}\operatorname{Var}(D_j)
       +\tfrac{1953}{1250}n_j,\qquad
\lim_{j\to\infty}\operatorname{Var}(D_j)/n_j=\tfrac{434}{2475}.$$

In fact $(D_j-2n_j/5)/\sqrt{n_j}$ converges in law to a centered Gaussian of variance $434/2475$. Write $Y_j$ for that normalized variable. Given the previous cover,
$$Y_{j+1}=-\tfrac1{10}Y_j+\xi_{j+1},$$
where $\xi_{j+1}$ is the sum of $n_j$ conditionally independent, centered, uniformly bounded summands divided by $3\sqrt{n_j}$. The variance recursion implies $D_j/n_j\to2/5$ in mean square. Thus the conditional variance of $\xi_{j+1}$ converges in probability to $\sigma^2=(1953/1250)/9$. At any fixed real $t$, a third-order Taylor estimate for the factors of its conditional characteristic function gives
$$\mathbb{E}[e^{it\xi_{j+1}}\mid G_j\text{ cover}]
   =\exp(-t^2\operatorname{Var}(\xi_{j+1}\mid G_j\text{ cover})/2)+O_t(n_j^{-1/2}).$$
The conditional characteristic functions therefore converge in $L^1$ to $e^{-t^2\sigma^2/2}$. Repeated conditioning gives joint convergence of each fixed number of consecutive innovations to independent centered Gaussians of variance $\sigma^2$. Iterate the displayed recursion for $k$ steps. The remaining term has $L^2$ norm at most $10^{-k}\sup_j\|Y_j\|_2$, which vanishes as $k\to\infty$. The limiting variance is $\sigma^2/(1-10^{-2})=434/2475$.

## Verification and attribution

PetersenCoverCertificate.lean contains the local finite calculation and the tree elimination proof. The global gluing arguments, interval formulas and probabilistic corollary are mathematical proofs given above. The separate one-file catalogue reduction converts a color-triangle labeling into the four odd edge subsets in the formal statement. Its official checker accepted with propext, Classical.choice and Quot.sound. Its two open hypotheses are the general existence of a five-cycle double cover and strict improvement of any marked cover missing more than one tenth of the vertices.

The coordinating Codex agent commissioned and tested two independent full-cover programs. Gaston's Qwen3.8-27B-UD-Q5_K_XL and Beauty's Qwen3.6-35B-A3B-UD-Q4_K_M each needed a second programming prompt. Both second responses were used unchanged and passed 250 comparisons against a brute-force oracle. Both emitted the same complete enumeration. The fixed-boundary xor calculation and the mathematical consequences above were developed separately.

To reproduce the local table with the project's pinned Lean installation, run `lake env lean PetersenCoverCertificate.lean`. The two profile declarations depend only on propext. The reconstruction and conservation declarations use a subset of propext, Classical.choice and Quot.sound. To replay either independent enumeration, run `python3 petersen-cdc-oracle.py gaston-petersen-covers-retry` or `python3 petersen-cdc-oracle.py beauty-petersen-covers-retry`. The two verified JSON outputs have SHA-256 `5ea8abc079c81a0b8b5dd4b6320f723c9b2f331ad4b28d50c51f18ac21203e2f`.
