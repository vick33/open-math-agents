def gaussian_prime(p):
    import math

    # Find a quadratic nonresidue modulo p
    # For p ≡ 1 (mod 4), -1 is a quadratic residue, so we need another nonresidue.
    # We'll find a quadratic nonresidue by testing small integers.
    
    def is_quadratic_residue(a, p):
        return pow(a, (p - 1) // 2, p) == 1

    # Find a quadratic nonresidue
    x = 2
    while is_quadratic_residue(x, p):
        x += 1

    # Compute x^((p-1)/4) mod p
    # Since x is a nonresidue, x^((p-1)/2) ≡ -1 (mod p)
    # So x^((p-1)/4) squared ≡ -1 (mod p)
    # Thus x^((p-1)/4) is a square root of -1 mod p
    r = pow(x, (p - 1) // 4, p)

    # Cornacchia's algorithm
    # We want to find a, b such that a^2 + b^2 = p
    # Start with a0 = p, a1 = r
    a0 = p
    a1 = r

    while a1 * a1 > p // 2:
        a0, a1 = a1, a0 % a1

    # Now a1 should satisfy a1^2 + b^2 = p for some b
    b_sq = p - a1 * a1
    b = math.isqrt(b_sq)
    if b * b != b_sq:
        # Try the other possibility: maybe we need to continue or check
        # Actually, Cornacchia's algorithm should work. Let's verify.
        # If it doesn't work, there might be an issue with the nonresidue choice.
        # But for p ≡ 1 (mod 4), this should work.
        raise ValueError("Failed to find representation")

    a, b = a1, b
    if a > b:
        a, b = b, a

    return (a, b)
