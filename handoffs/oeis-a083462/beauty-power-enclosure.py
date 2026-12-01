def scaled_power(e, digits):
    if e == 0:
        return (1, 1, 0)
    
    # We need to compute 2**e as an interval [lo, hi] * 10**s
    # where lo and hi have at most 'digits' significant digits.
    # We use exponentiation by squaring, maintaining an interval [lo, hi]
    # such that lo <= 2**current_e <= hi.
    # To keep the number of digits manageable, we rescale by powers of 10.
    
    # Initial interval for 2^1: [2, 2]
    lo, hi = 2, 2
    s = 0  # scale factor: result is lo * 10^s <= 2^e <= hi * 10^s
    
    # We'll process bits of e from LSB to MSB? 
    # Actually, exponentiation by squaring typically goes from MSB to LSB or uses recursion.
    # Let's use a standard binary exponentiation approach, but we need to handle the interval multiplication carefully.
    
    # Alternative: Use the fact that 2**e = (2**(e//2))^2 if e is even, etc.
    # But we need to maintain the interval property.
    
    # Let's use a recursive-like iterative approach with squaring.
    # We'll build the result by processing bits of e.
    
    # Actually, let's use the method of repeated squaring on the exponent.
    # We maintain a current base interval [b_lo, b_hi] and a result interval [r_lo, r_hi].
    # Initially, result is [1, 1] (for 2^0), base is [2, 2] (for 2^1).
    
    r_lo, r_hi = 1, 1
    r_s = 0
    
    b_lo, b_hi = 2, 2
    b_s = 0
    
    exp = e
    
    while exp > 0:
        if exp % 2 == 1:
            # Multiply result by base: [r_lo, r_hi] * [b_lo, b_hi]
            # New lo = floor(r_lo * b_lo / 10^k) * 10^k? No, we need to rescale.
            # The product of two numbers with s1 and s2 scale factors has scale s1 + s2.
            # But we want to keep the mantissas within 'digits' digits.
            
            # Multiply the mantissas:
            new_lo = r_lo * b_lo
            new_hi = r_hi * b_hi
            
            # Determine the scale: r_s + b_s
            new_s = r_s + b_s
            
            # Rescale to keep digits <= digits
            # We need to find a divisor (power of 10) such that the number of digits in new_lo and new_hi is <= digits.
            # Actually, we want to keep the significant digits. Let's normalize.
            
            # Count digits in new_lo and new_hi
            # We want to divide by 10^k such that the result has at most 'digits' digits.
            # But we also need lo <= hi, and we need to ensure lo >= 1.
            
            # Let's find the maximum number of digits in new_lo and new_hi.
            # We can use string conversion or log10, but we can't use log10.
            # We can count digits by repeated division or by comparing with powers of 10.
            
            # Let's find the smallest k such that new_lo // 10^k < 10^digits and new_hi // 10^k < 10^digits.
            # Actually, we want to keep the most significant digits.
            
            # Let's find the number of digits in new_hi (the larger one).
            # We can do this by comparing with powers of 10.
            
            # To avoid large numbers, let's use a different approach.
            # We'll keep the mantissas in the range [10^(digits-1), 10^digits - 1] approximately.
            
            # Let's find the scale factor to apply.
            # We want to divide new_lo and new_hi by 10^k such that the result has at most 'digits' digits.
            # k = max(0, num_digits(new_hi) - digits)
            
            # Let's compute num_digits for new_hi.
            temp = new_hi
            num_digits_hi = 0
            while temp > 0:
                num_digits_hi += 1
                temp //= 10
            
            num_digits_lo = 0
            temp = new_lo
            while temp > 0:
                num_digits_lo += 1
                temp //= 10
            
            max_digits = max(num_digits_hi, num_digits_lo)
            
            if max_digits > digits:
                k = max_digits - digits
                divisor = 10 ** k
                new_lo = new_lo // divisor  # floor
                new_hi = (new_hi + divisor - 1) // divisor  # ceil
                new_s += k
            else:
                # No rescaling needed, but we might want to normalize to keep digits consistent.
                # Actually, if max_digits <= digits, we can keep as is.
                pass
            
            r_lo, r_hi, r_s = new_lo, new_hi, new_s
        
        # Square the base: [b_lo, b_hi] * [b_lo, b_hi]
        new_b_lo = b_lo * b_lo
        new_b_hi = b_hi * b_hi
        
        new_b_s = b_s + b_s
        
        temp = new_b_hi
        num_digits_hi = 0
        while temp > 0:
            num_digits_hi += 1
            temp //= 10
        
        num_digits_lo = 0
        temp = new_b_lo
        while temp > 0:
            num_digits_lo += 1
            temp //= 10
        
        max_digits = max(num_digits_hi, num_digits_lo)
        
        if max_digits > digits:
            k = max_digits - digits
            divisor = 10 ** k
            new_b_lo = new_b_lo // divisor
            new_b_hi = (new_b_hi + divisor - 1) // divisor
            new_b_s += k
        
        b_lo, b_hi, b_s = new_b_lo, new_b_hi, new_b_s
        
        exp //= 2
    
    # Now we have r_lo * 10^r_s <= 2^e <= r_hi * 10^r_s
    # We need to ensure 1 <= r_lo <= r_hi and r_s >= 0.
    # Also, we need to normalize if r_hi has more than digits digits.
    
    # Check if r_hi has more than digits digits.
    temp = r_hi
    num_digits_hi = 0
    while temp > 0:
        num_digits_hi += 1
        temp //= 10
    
    if num_digits_hi > digits:
        k = num_digits_hi - digits
        divisor = 10 ** k
        r_lo = r_lo // divisor
        r_hi = (r_hi + divisor - 1) // divisor
        r_s += k
    
    # Ensure r_lo >= 1. If r_lo is 0, set it to 1.
    if r_lo < 1:
        r_lo = 1
    
    # Ensure r_s >= 0. It should be, but let's check.
    if r_s < 0:
        # This shouldn't happen with our logic, but just in case.
        # If r_s < 0, we need to multiply by 10^-r_s, which means dividing the mantissas.
        # But this would reduce precision. Let's assume r_s >= 0.
        pass
    
    return (r_lo, r_hi, r_s)
