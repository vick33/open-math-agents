import math

def cornacchia_pairs(factors):
    """
    Given a list of pairs (a, b) where a^2 + b^2 = p is a prime congruent to 1 mod 4,
    find all ordered positive integer pairs (x, y) such that x^2 + y^2 = product of these primes.
    """
    if not factors:
        return []
    
    # Calculate N = product of (a^2 + b^2) for each pair
    N = 1
    for a, b in factors:
        N += a * a + b * b - 1  # This is wrong, let's fix it
        # Actually, N is the product of the primes.
        # Each pair (a,b) corresponds to a prime p = a^2 + b^2.
        pass
    
    # Let's recalculate N correctly
    N = 1
    for a, b in factors:
        p = a * a + b * b
        N *= p
    
    # For each prime p = a^2 + b^2, find a root r such that r^2 ≡ -1 (mod p)
    # We can use the fact that if p = a^2 + b^2, then (a/b)^2 ≡ -1 (mod p)
    # So r = a * b^(-1) mod p is a root of -1 mod p.
    
    roots_mod_p = []
    for a, b in factors:
        p = a * a + b * b
        # Find modular inverse of b mod p
        b_inv = pow(b, -1, p)
        r = (a * b_inv) % p
        roots_mod_p.append((p, r))
    
    # Combine roots using CRT to get a root r such that r^2 ≡ -1 (mod N)
    # We need to combine all (p_i, r_i) pairs.
    # CRT: x ≡ r_i (mod p_i) for all i.
    
    # Start with the first congruence
    current_r = roots_mod_p[0][1]
    current_m = roots_mod_p[0][0]
    
    for i in range(1, len(roots_mod_p)):
        p_i, r_i = roots_mod_p[i]
        # Solve: x ≡ current_r (mod current_m)
        #        x ≡ r_i (mod p_i)
        # x = current_r + k * current_m
        # current_r + k * current_m ≡ r_i (mod p_i)
        # k * current_m ≡ (r_i - current_r) (mod p_i)
        
        diff = (r_i - current_r) % p_i
        m_inv = pow(current_m, -1, p_i)
        k = (diff * m_inv) % p_i
        
        current_r = current_r + k * current_m
        current_m *= p_i
    
    # Now current_r is a root of -1 mod N.
    # We also have -current_r mod N as another root.
    # And we need to consider all sign combinations from the individual primes.
    # Actually, the CRT combination above gives one specific root.
    # But there are 2^k combinations of signs for the k primes.
    # However, the problem asks for ALL ordered positive integer (x,y).
    # The standard approach is to use Cornacchia's algorithm with each root.
    
    # Let's generate all possible roots mod N by combining signs.
    # For each prime p_i, we have two roots: r_i and p_i - r_i.
    # We need to combine these using CRT.
    
    # This can be done by iterating through all 2^k combinations.
    # But k can be up to 15, so 2^15 = 32768, which is manageable.
    
    # Let's precompute the roots and moduli
    primes = [p for p, r in roots_mod_p]
    roots = [r for p, r in roots_mod_p]
    
    all_roots = []
    
    # Iterate through all 2^k combinations
    for mask in range(1 << len(primes)):
        # Construct the residues for CRT
        residues = []
        for i in range(len(primes)):
            if mask & (1 << i):
                residues.append((primes[i] - roots[i]) % primes[i])
            else:
                residues.append(roots[i])
        
        # Combine using CRT
        r = residues[0]
        m = primes[0]
        for i in range(1, len(primes)):
            p_i = primes[i]
            r_i = residues[i]
            diff = (r_i - r) % p_i
            m_inv = pow(m, -1, p_i)
            k = (diff * m_inv) % p_i
            r = r + k * m
            m *= p_i
        
        all_roots.append(r % N)
    
    # Now apply Cornacchia's algorithm for each root
    solutions = set()
    
    for r in all_roots:
        # Cornacchia's algorithm:
        # Given N and r such that r^2 ≡ -1 (mod N), find x, y such that x^2 + y^2 = N.
        # Start with a_0 = N, a_1 = r.
        # While a_i^2 > N, set a_{i+1} = a_{i-1} mod a_i.
        # When a_i^2 <= N, check if N - a_i^2 is a perfect square.
        
        a, b = N, r
        while a * a > N:
            a, b = b, a % b
        
        # Now a^2 <= N
        remainder = N - a * a
        sqrt_rem = math.isqrt(remainder)
        if sqrt_rem * sqrt_rem == remainder:
            # We found a solution: (a, sqrt_rem)
            # Add both orientations
            solutions.add((a, sqrt_rem))
            solutions.add((sqrt_rem, a))
    
    # Filter for positive integers and sort
    result = []
    for x, y in solutions:
        if x > 0 and y > 0:
            result.append((x, y))
    
    result.sort()
    return result
