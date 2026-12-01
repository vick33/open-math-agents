def admissible_coefficients(factors):
    """
    factors: list of (p, a, b) for distinct odd primes p = a^2 + b^2, p ≡ 1 mod 4.
    N = 2 * product of all p.
    Enumerate all Gaussian integer products (1+i) * prod(choice for each prime)
    where choice is a+bi or a-bi, and multiply by any of the four units {1, i, -1, -i}.
    Collect distinct signed real parts A such that:
      A mod 8 == 1
      For every listed p, pow(A % p, (p-1)//2, p) == 1 (i.e., A is a quadratic residue mod p)
    Return sorted list of all such A.
    """
    from itertools import product as iter_product
    
    # Parse factors
    primes_info = []
    for (p, a, b) in factors:
        primes_info.append((p, a, b))
    
    n_primes = len(primes_info)
    
    # Generate all combinations of choices for each prime: (a+bi) or (a-bi)
    # We'll represent Gaussian integers as (real, imag) tuples
    # Start with (1+i) = (1, 1)
    
    # For each prime, we have two choices: (a, b) or (a, -b)
    # We need to enumerate all 2^n_primes combinations
    
    # Units: 1, i, -1, -i correspond to multiplying by (1,0), (0,1), (-1,0), (0,-1)
    units = [(1, 0), (0, 1), (-1, 0), (0, -1)]
    
    def mul_gaussian(z1, z2):
        """Multiply two Gaussian integers (a+bi) * (c+di) = (ac-bd) + (ad+bc)i"""
        a, b = z1
        c, d = z2
        return (a * c - b * d, a * d + b * c)
    
    # Generate all base products (without units)
    # Start with (1, 1) which is (1+i)
    base = (1, 1)
    
    # For each prime, multiply by either (a, b) or (a, -b)
    # We'll use recursion or iterative approach
    
    # Collect all possible products (before applying units)
    all_products = [(1, 1)]  # Start with (1+i)
    
    for (p, a, b) in primes_info:
        new_products = []
        for (r, i) in all_products:
            # Choice 1: multiply by (a + bi)
            z1 = mul_gaussian((r, i), (a, b))
            new_products.append(z1)
            # Choice 2: multiply by (a - bi)
            z2 = mul_gaussian((r, i), (a, -b))
            new_products.append(z2)
        all_products = new_products
    
    # Now apply all four units to each product and collect real parts
    results = set()
    
    for (r, i) in all_products:
        for (ur, ui) in units:
            # Multiply by unit
            zr, zi = mul_gaussian((r, i), (ur, ui))
            A = zr  # signed real part
            
            # Check A mod 8 == 1
            # In Python, % can return negative values for negative numbers, so we need to handle this
            # We want A ≡ 1 (mod 8), meaning A % 8 == 1 in the mathematical sense
            # Python's % operator: -7 % 8 = 1, so it works correctly for our purpose
            if A % 8 != 1:
                continue
            
            # Check quadratic residue condition for each prime
            valid = True
            for (p, a, b) in primes_info:
                # Compute pow(A % p, (p-1)//2, p)
                # A % p should be in [0, p-1]
                A_mod_p = A % p
                if pow(A_mod_p, (p - 1) // 2, p) != 1:
                    valid = False
                    break
            
            if valid:
                results.add(A)
    
    return sorted(results)
