def invert_prime(matrix, mod):
    """
    Compute the inverse of a square integer matrix over the prime field Z/mod Z.
    
    Args:
        matrix: List of lists of integers representing the matrix.
        mod: A prime number defining the field.
        
    Returns:
        The inverse matrix as a list of lists of integers (elements in [0, mod-1]),
        or None if the matrix is singular.
    """
    n = len(matrix)
    if n == 0:
        return None
    
    # Create a copy of the matrix and an identity matrix for augmentation
    # We work with copies to avoid mutating the input
    aug = []
    for i in range(n):
        row = [x % mod for x in matrix[i]]
        # Identity matrix part
        identity_row = [0] * n
        identity_row[i] = 1
        aug.append(row + identity_row)
    
    # Gauss-Jordan elimination with partial pivoting
    for col in range(n):
        # Find pivot row
        pivot_row = None
        max_val = -1
        for row in range(col, n):
            val = abs(aug[row][col])
            if val != 0:
                # We want the largest absolute value for stability, 
                # but in modular arithmetic, any non-zero is a unit.
                # However, for consistency, let's just pick the first non-zero.
                if pivot_row is None:
                    pivot_row = row
                    break
        
        if pivot_row is None:
            # Column is all zeros, matrix is singular
            return None
        
        # Swap current row with pivot row
        if pivot_row != col:
            aug[col], aug[pivot_row] = aug[pivot_row], aug[col]
        
        # Scale pivot row so that the pivot element becomes 1
        pivot_val = aug[col][col]
        # Compute modular inverse of pivot_val
        inv_pivot = pow(pivot_val, mod - 2, mod)
        
        for j in range(2 * n):
            aug[col][j] = (aug[col][j] * inv_pivot) % mod
        
        # Eliminate other rows
        for row in range(n):
            if row != col:
                factor = aug[row][col]
                if factor != 0:
                    for j in range(2 * n):
                        aug[row][j] = (aug[row][j] - factor * aug[col][j]) % mod
    
    # Extract the inverse matrix from the augmented part
    inverse = []
    for i in range(n):
        inverse.append([aug[i][n + j] % mod for j in range(n)])
    
    return inverse
