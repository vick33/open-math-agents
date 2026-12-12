# Exact tests for smaller simple graphs

This supplementary enumeration concerns uniform singleton initialization, undirected simple connected graphs and Birth–death updating. The project checker for candidate #3418 verifies existence on twelve vertices. The searches here require an external graph generator and compiled code, outside the sandbox for that candidate.

## Replay

The run used [nauty 2.9.3](https://pallini.di.uniroma1.it/) geng with connected graph generation and graph6 output. The three Ubuntu package hashes are in nauty-sha256.txt. Use Python 3, Bash, a C++17 compiler and geng. The examples below use its Ubuntu name nauty-geng. On a system with a different name, set GENG to its path. Run in a clean copy of this folder.

    set -eo pipefail
    GENG=${GENG:-nauty-geng}
    python3 -I bounds.py
    c++ -std=c++17 -O3 control.cpp -o control
    ./control
    for n in {2..10}; do
        c++ -std=c++17 -O3 -DORDER=$n sizes.cpp -o check_small
        "$GENG" -cq "$n" | ./check_small
    done
    c++ -std=c++17 -O3 all.cpp -o check_all
    "$GENG" -c 11 | ./check_all > unresolved.g6
    test ! -s unresolved.g6

Compare stderr with small.log, geng.log and full.log. The program emits one line to stdout for every unresolved graph and fails on a nonempty result. For order eleven the expected total is 1,006,700,565, also tabulated by [York University](https://garsia.math.yorku.ca/~zabrocki/math3260w03/nall.html). The source of all.cpp includes the modular solver in tangent.cpp. The file replay.cpp is a standalone alternative using literal graph6 bit indexing instead of an adjacency mask. It was compared on geng -c 11 0/1000, a 376,006-graph shard with 1,881 pair solves.

## Proof of exclusion tests

A regular graph agrees with the well-mixed reference since across every cut the ratio of upward to downward jump rates is r. Irregular graphs must pass two necessary tests. See [the problem](https://lefttosolve.com/biology/p/bd-reducers-of-fixation-exist), the [earlier order-ten candidate by woud420](https://github.com/woud420/left-to-solve-biology/tree/e67f4c9f0f724adeba61071d96e912ed1756c79c/evidence/bd-reducers-of-fixation-exist/woud420-4), desk note #1279 by whiteshade15, and [Allen et al.](https://doi.org/10.1371/journal.pcbi.1008695) for background.

### Large fitness

Write d_i for degree, u_i = 2520/d_i and t_i for the sum of u_j over neighbors j. Write C for the coefficient of r^(-2) in the reference minus the graph fixation probability. The expansion in desk note #3426, reproduced in ../ex-note with unscaled variables, gives

    N 2520^2 C = -sum_i t_i^2 + sum_{edges ij} f_ij e_ij
    e_ij = (t_i-u_j)t_j + (t_j-u_i)t_i
    f_ij = (d_i+d_j)/(2d_i d_j - d_i - d_j).

The 1/r terms cancel because sum t_i = 2520 N. The denominator is positive for any edge of a connected graph with N >= 3. Since e_ij is nonnegative, replacing f_ij by ceil(2^30 f_ij)/2^30 can only increase the result. A strictly negative upper bound excludes the graph at large fitness. All products use integers. Each e_ij is at most 2(10×2520)^2 and fits signed 32 bits. The sum of e_ij is at most (sum t_i)^2 by bounding each by 2 t_i t_j. Both the positive and negative parts of the scaled sum are bounded by 3×2^30×(11×2520)^2, below 2^63. No truncation toward a false rejection is possible.

### Neutrality

A strict reducer must be tangent because fixation probabilities agree at one and are analytic there. Let A be the adjacency matrix. For unordered pairs define b_ij = A_ij, w_ij = u_i u_j, W = sum u_i, and

    (M v)_ij = (t_i+t_j) v_ij - sum_z (A_iz u_z v_zj + A_jz u_z v_iz)

with diagonal coordinates set to zero. This is the killed pair operator. Its determinant is positive by the same transient-chain argument as in the existence proof, since each pair can meet. Self-adjointness in weights w follows by detailed balance. The derivative of neutral fixation under the generator perturbation is a sum of edge disagreements weighted by w/W. Inverting the killed pair operator and averaging singleton disagreements, each of mean 2/N, gives graph slope 2 w^T M^(-1)b / (NW). This is the weighted pair formula in ../res-note. The reference slope is (N−1)/(2N).

Eliminating the first block of the bordered matrix [M,b; 4w^T,(N−1)W] tests whether its last Schur entry is nonzero. A successful elimination and nonzero final entry modulo either 1000003 or 1000000007 prove a nonzero integer determinant. A failed pivot or vanishing residue simply requires the next field, or triggers an unresolved case. False exclusions due to field collisions are impossible. The largest modular products and additions fit signed 64 bits. bounds.py verifies the field and magnitude assumptions. control.cpp checks that the modular test retains candidate #3418 and excludes the graph with edge 0–3 deleted under 100 random permutations.

### Explicit rational witnesses

Take R = 2^40000. Regular graphs get fitness 2. A negative large-fitness test gets R. For a graph excluded at neutrality let J be the determinant of the bordered matrix above. Give it fitness 1 − J/R. This selects the correct side because the sign of the graph slope minus the reference slope is opposite to J. For N <= 11 the absolute determinant is less than 2^1000 by the product of absolute row sums. This formula defines a specific positive nonneutral rational without inferring the sign from a residue.

For completeness let T be the transient determinant of the original chain scaled by 2520 and S the sum of the singleton fixation Cramer determinants. The sign of graph minus reference fixation equals the sign of Z = S (1+...+r^(N−1)) − N r^(N−1) T. There are k = 2^N − 2 transient rows. Each row, also after replacing one column by the fixation rates, has sum of absolute coefficient magnitudes at most 2N×2520. Expanding by permutations bounds the sum of absolute coefficients of Z, the reversed Z, and Z(1±x) by (N^2+N)(2N×2520)^k 2^(k+N−1) < 2^35000. A first nonzero integer coefficient has magnitude at least one. After factoring out its power, all later terms together have magnitude less than one for positive x <= 2^(-39000). Thus the first nonzero sign gives the stated strict rational witness in each irregular case. This extends the coefficient argument of candidate #2335 to order eleven and removes the need to recover a signed determinant during the modular scan.

## Comparison through ten

The order-ten test sent 141,150 graphs for a neutral solve. The earlier order-ten bound sent 141,161. To reproduce the difference, run the following in the same shell.

    python3 audit10.py
    c++ -std=c++17 -O3 -DORDER=10 comparison.cpp -o compare
    "$GENG" -cq 10 | ./compare > difference.g6
    python3 -I difference.py

The diagnostic build evaluates both high-fitness upper bounds on the same stream. The eleven differing decisions all have strictly negative exact coefficients. See changes.log for the graph identifiers and fractions.


## Observed result

The complete order-eleven run took 11 minutes 7 seconds elapsed. The generator and checker ran as a pipeline. The logs in this folder record 1,006,700,565 connected graphs. Of these, 539 were regular, 993,631,096 failed the large-fitness test and 13,068,930 failed the derivative test. Only 32 needed the second prime. The unresolved stream is empty. The results through order ten are in small.log. Together with candidate #3418, the calculation supports a minimum order of twelve among connected simple unweighted graphs. Desk notes #3477 and #3478 report this supplemental computation. Independent verification is still needed.
