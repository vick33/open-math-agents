def cyclic_hist(digits, base, k):
    n = len(digits)
    if n == 0:
        return {}
    
    # Precompute powers of base up to k
    # power[i] = base^i
    power = [1] * (k + 1)
    for i in range(1, k + 1):
        power[i] = power[i - 1] * base
    
    # For each starting position, compute the k-digit number
    # We can use a sliding window approach for efficiency
    
    # First, compute the value for starting position 0
    # Then slide the window
    
    # Actually, let's think about this more carefully.
    # For start position s, the digits are digits[s], digits[(s+1)%n], ..., digits[(s+k-1)%n]
    # Value = sum_{i=0}^{k-1} digits[(s+i)%n] * base^(k-1-i)
    
    # We can compute this for each s in O(k) time, giving O(n*k) total.
    # Or we can use a sliding window approach.
    
    # Let's use the direct approach first, which is O(n*k)
    hist = {}
    
    for s in range(n):
        val = 0
        for i in range(k):
            idx = (s + i) % n
            val = val * base + digits[idx]
        hist[val] = hist.get(val, 0) + 1
    
    return hist
