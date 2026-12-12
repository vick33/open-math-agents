# Reproducing the 12-vertex result

The [candidate commit](https://github.com/vick33/left-to-solve-biology/commit/43293967412037571dac63e1e93cca31fd6a5ef6) contains README.md, run.py and claim.json. These three files make the self-contained existence certificate. The official local checker reported [1,1] in 139 seconds (official.log). Independent review #3868 passed, including a separate Docker replay in 138 seconds and a modular reconstruction of all 226 positive coefficients. [PR 359](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/359) preserves the exact reviewed commit. The GitHub Actions run requires attention. The [problem](https://lefttosolve.com/biology/p/bd-reducers-of-fixation-exist) concerns an abstract stochastic model of fixation.

## Replay

From this directory use Python 3.12 with assertions enabled.

    python3 -I run.py
    python3 -I coefficients.py
    python3 -I cross.py

The second command regenerates coefficients.json from the original determinant table unscaled.txt. Each table row gives integer r, det M at r before row gcd normalization, and the two bordered determinants for fixation and extinction. These have a common scale relative to the final verifier. The JSON file gives ascending coefficients of D, Q and P, with common content removed. The fixation probability is Q/(12D). The comparison with well-mixed fixation has numerator r^11 (1-r)^2 P over 12 D (1+...+r^11).

The third command needs NumPy. It uses a different graph labeling and discovers its own 229 transient classes by repeatedly splitting configurations with different outgoing rates to the current classes. It rechecks the sign identity by direct convolution, then solves 24 linear systems in each of two prime fields and verifies every original labelled equation as well as the reported uniform mean. These are diagnostic checks. The integer proof of the all-fitness sign is run.py.

## Search and supplemental calculations

The electrical test and high-fitness criterion are recorded in desk notes #3414 and #3426, reproduced in res-note and ex-note. In the initial discovery search, scan.cpp tested graph pairs made of circulants on Z/(ma) and Z/(mb), with every cross edge joining vertices congruent modulo m. For each circulant a bit mask lists allowed nonzero distances. Fourier modes outside the common Z/m sector are diagonal and the remaining nonconstant modes give two by two blocks of the conductance Laplacian. The constant sector is centered using inverse-degree weights. The scanner compares the two diagonal values with a floating tolerance. This step only generated leads. Run resistance.py to check the five retained parameter sets in hits with exact fractions, and exclusion.py with SymPy to verify the polynomial sign argument for the two-cell obstruction.

    c++ -std=c++17 -O3 scan.cpp -o scan
    ./scan > hits
    python3 -I resistance.py
    python3 -I exclusion.py

The [partition search](search/README.md) includes the scoped uniqueness result for order 12. The [full graph search](order/README.md) is a separate calculation for smaller orders. Each requires additional software outside the official Python sandbox. The candidate itself makes no claim of minimality.

