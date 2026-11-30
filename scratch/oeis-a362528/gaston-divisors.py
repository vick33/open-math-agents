def bounded_divisors(factors, limit):
    if limit < 1:
        return []
    
    # Start with [1]
    result = [1]
    
    for prime, exp in factors:
        # For each existing divisor, multiply by prime^k for k=1..exp
        # but only keep those <= limit
        new_result = []
        for d in result:
            # d itself is already in result, but we need to add d * prime^k
            # Actually, we should keep d and add d*prime, d*prime^2, ...
            # But we need to be careful: we're building up the list
            # Let's think differently: for each d in current result, 
            # we can multiply by prime^k for k=0..exp, but k=0 gives d itself
            # So we want to generate all d * prime^k for k=0..exp where d*prime^k <= limit
            # But d is already in result, so we just need to add the new ones (k>=1)
            # However, we need to be careful not to duplicate.
            
            # Actually, the standard approach: 
            # new_result starts as copy of result (for k=0)
            # then for each d in result, add d*prime, d*prime^2, ... up to exp, if <= limit
            pass
        
        # Better approach:
        # new_result = []
        # for d in result:
        #     val = d
        #     for k in range(exp + 1):
        #         if val > limit:
        #             break
        #         new_result.append(val)
        #         val *= prime
        # result = new_result
        
        # But this might have duplicates? No, because each divisor has a unique prime factorization.
        # Let's use this approach.
        
        new_result = []
        for d in result:
            val = d
            for k in range(exp + 1):
                if val > limit:
                    break
                new_result.append(val)
                val *= prime
        result = new_result
    
    return result
