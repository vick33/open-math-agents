def best_product(m, masks):
    n = len(masks)
    full_mask = (1 << m) - 1
    memo = {}

    def dp(U, used):
        if (U, used) in memo:
            return memo[(U, used)]
        
        # Option to stop
        best = 1
        
        # Try each unused row
        for i in range(n):
            if not (used & (1 << i)):
                # Two choices for the row: mask or complement
                for S in (masks[i], (~masks[i]) & full_mask):
                    new_U = U | S
                    # Check if new bits are added
                    if new_U != U:
                        gain = m - new_U.bit_count() + 1
                        # Recurse
                        val = gain * dp(new_U, used | (1 << i))
                        if val > best:
                            best = val
        
        memo[(U, used)] = best
        return best

    return dp(0, 0)
