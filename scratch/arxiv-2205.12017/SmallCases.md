# Decision certificates at m=2q+2

The three smaller cases `q=2,3,4` have independent finite certificates, requiring only two facts about the labels. Two different zero `q`-subsets cannot have `q−1` common elements, by cancellation and distinctness. The pairs summing to `T` form a matching. Extend that matching arbitrarily to a perfect matching of the even-sized label set and rename the pairs `{0,1},{2,3},…`. Avoiding the entire matching suffices.

At each certificate node some zero `q`-subsets are known. The node supplies an ordering differing on all three possible omitted pairs from the perfect matching: the first pair, the last pair, and the two ends. All its `2q`-windows are consequently safe. The verifier checks the order avoids every known zero `q`-subset as a consecutive interval. If the order fails, one of its `q`-windows must be a new zero subset, intersecting every known one in at most `q−2` labels. The verifier follows one child for every such window. A node with no children proves its order works. Induction from the leaves proves success for every possible zero-subset family. The certificates have 11, 26, and 70 nodes, respectively. Their separate verifier reconstructs each window and every compatible child from the permutation; it uses only the standard Python library.

    python3 check_small.py small-cases.json.gz
    python3 check_small.py small-cases.json.gz --generate

