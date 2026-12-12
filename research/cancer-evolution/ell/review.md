# The suppression gap on ℓ-graphs

The [source candidate by woud420](https://github.com/woud420/left-to-solve-biology/tree/c86322fd27565ecdce836b90e51eb2ebc187f3d1/evidence/ell-graph-suppressors-moran-bd/woud420-2) contains the original run.py, claim.json and README.md. These three files are preserved here for review and shared under [CC BY-SA 4.0](https://creativecommons.org/licenses/by-sa/4.0/). See [Alcalde Cuesta et al.](https://pmc.ncbi.nlm.nih.gov/articles/PMC5503266/) for the graph and updating rule.

A positive gap means the fixation probability of a uniformly placed mutant is below the well-mixed reference value at the same fitness. The calculations concern a finite stochastic model. They make no inference about treatment or clinical outcomes.

## Scope

- Candidate #3434 gives the rational functions and global shape tests through order 66, with a separate argument for all sufficiently large orders. The large-order argument leaves the first applicable order unspecified.
- Our [desk note #3521](peaks.txt) checks the derivatives at the reported peak brackets and extends the local calculation to every even order through 130. In each bracket we prove strict concavity and a derivative changing from positive to negative. Beyond 66 this certifies a particular local peak. It leaves open the number of extrema outside the bracket.
- Our [desk note #3517](weighted.txt) bounds all fixed derivatives of the stochastic remainder near the limiting peak. It yields the next terms in the peak location and height. These asymptotic statements concern the limit of large graphs.

## Replay of the supplemental checks

Run in this directory with Python 3.12 and NumPy 2.2.6. SymPy is needed for the last two scripts only.

    python3 -I drift.py
    python3 -I endpoints.py > endpoints.log
    python3 extend.py > extended.log
    python3 -I curvature.py > curvature.log
    python3 -I jet.py
    python3 -I displacement.py

The scripts read only the source literals they need from the candidate. The original source SHA-256 is checked before decoding its table or bracket list. The separate official check executes the whole source and records its result in check.log.

**drift.py** tests the polynomial witness in the original two mutant-count coordinates i,j. At each of the 36 nodes i+j ≤ 7 it computes all coefficients of the drift directly by the transition rates. The table has count degree at most five and the rates at most two. The triangular lattice therefore determines each polynomial. Mixed finite differences give its expansion in the binomial basis. Vanishing high-degree coefficients in that basis is equivalent to the total degree bound in ordinary monomials. The audit also checks the neutral constant and linear identities including absent entries.

**endpoints.py** uses a separate count chain without exchange symmetry. Integer residuals of the scaled fixation equation and its derivative certify a bound on each slope. The last column is the smaller integer ratio of the estimated absolute slope to its certified error at the two endpoints. **extend.py** chooses further brackets by secant estimates and then verifies both signs. The logs give the order and lower bracket index in the first two columns.

**curvature.py** rechecks all endpoint signs from the two logs. It carries the Taylor recurrence through degree twelve and adds a rigorous upper bound on the omitted tail. The last two columns give a lower bound for minus the second derivative throughout the interval, and an upper bound on the discarded tail, in units of 10^-12. See peaks.txt for the inequalities.

**jet.py** performs truncated power series division in the cubic number field of the limiting critical point. **displacement.py** uses exact symbolic differentiation instead. Both check the third-order singleton identity stated in the source README. The source verifier checks the leading coefficient directly but omits an explicit check for that later identity. The two independent calculations recover identical isolated coefficients with rational endpoint bounds from bisection. The order-five asymptotic expansion for the peak height uses stationarity to cancel the terms involving the second displacement coefficient.
