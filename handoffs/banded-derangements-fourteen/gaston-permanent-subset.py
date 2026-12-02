def perm_subset(n, p, q, weights, mod):
    if n == 0:
        return 1 % mod
    # A[i][j] = weights[j - i + p] if -p <= j - i <= q else 0
    # We compute the permanent using DP over subsets of columns.
    # dp[mask] = sum of products for assigning the first popcount(mask) rows to the columns in mask.
    # For row i (0-indexed), we assign it to a column j not yet used.
    # The value is A[i][j] = weights[j - i + p] if -p <= j - i <= q else 0.
    
    # dp[mask] where mask is a bitmask of used columns.
    # Number of rows assigned = popcount(mask).
    # We iterate over masks, and for each mask, we try to add a new column j.
    
    # Initialize dp[0] = 1
    dp = [0] * (1 << n)
    dp[0] = 1 % mod
    
    for mask in range(1 << n):
        if dp[mask] == 0:
            continue
        i = bin(mask).count('1')  # number of rows already assigned
        if i >= n:
            continue
        # Try to assign row i to a column j not in mask
        for j in range(n):
            if mask & (1 << j):
                continue
            # Check if A[i][j] is non-zero
            diff = j - i
            if -p <= diff <= q:
                val = weights[diff + p] % mod
                if val != 0:
                    new_mask = mask | (1 << j)
                    dp[new_mask] = (dp[new_mask] + dp[mask] * val) % mod
            # else A[i][j] = 0, skip
    
    return dp[(1 << n) - 1] % mod
