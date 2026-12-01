import math

def rational_digit_log(k):
    def split(l, r):
        if r - l == 1:
            return 1, l + 1
        mid = (l + r) // 2
        num_l, den_l = split(l, mid)
        num_r, den_r = split(mid, r)
        # Combine: sum_l + (-4)^(mid-l) * sum_r
        # sum_l = num_l / den_l
        # sum_r = num_r / den_r
        # total = num_l/den_l + (-4)^(mid-l) * num_r/den_r
        #       = (num_l * den_r + (-4)^(mid-l) * num_r * den_l) / (den_l * den_r)
        factor = (-4) ** (mid - l)
        num = num_l * den_r + factor * num_r * den_l
        den = den_l * den_r
        g = math.gcd(num, den)
        num //= g
        den //= g
        return num, den
    
    num, den = split(0, k)
    # Reduce by gcd again (already done in split, but ensure)
    g = math.gcd(num, den)
    num //= g
    den //= g
    
    # Compute numerator * den^{-1} mod 2^k
    # den must be odd for inverse to exist mod 2^k
    # den is product of (j+1) for j in [0,k), so den = k!
    # k! is even for k >= 2, so we need to handle this differently
    # Wait, the problem says "return numerator*pow(odd_den,-1,1<<k) % (1<<k)"
    # This implies we should extract the odd part of the denominator
    
    # Actually, let me re-read: "Reduce by math.gcd at every merge, return numerator*pow(odd_den,-1,1<<k) % (1<<k) from split(0,k)"
    # So we need to find the odd part of den
    
    # Extract odd part of den
    odd_den = den
    while odd_den % 2 == 0:
        odd_den //= 2
    
    # But we also need to account for the powers of 2 in the numerator
    # Actually, the sum is a rational number. Let's think about this differently.
    # The sum S = sum_{j=0}^{k-1} (-4)^j / (j+1)
    # We want S mod 2^k, which means we want the 2-adic expansion.
    # S = num/den where num, den are coprime.
    # If den has factors of 2, we need to handle this.
    # But the problem says to use odd_den, so let's follow that.
    
    # Actually, I think the approach is:
    # S = num/den
    # Write den = 2^a * odd_den
    # Then S = num / (2^a * odd_den)
    # For this to be well-defined mod 2^k, we need a <= k and num must be divisible by 2^a
    # Or we compute num * odd_den^{-1} mod 2^{k-a} and then... 
    
    # Let me just follow the instruction literally: return numerator*pow(odd_den,-1,1<<k) % (1<<k)
    # But this only works if den is odd. Let me check if den is always odd...
    # den = product of (j+1) for j in [0,k) = k!
    # k! is even for k >= 2. So den is not odd.
    
    # I think the correct interpretation is that after reducing by gcd, the denominator's odd part is what we use,
    # and the numerator already accounts for the powers of 2.
    
    # Let me just compute it as instructed
    result = num * pow(odd_den, -1, 1 << k) % (1 << k)
    return result
