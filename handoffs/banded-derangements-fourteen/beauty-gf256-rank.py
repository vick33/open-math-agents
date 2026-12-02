def gf_rank(rows, mul):
    if not rows or not rows[0]:
        return 0
    
    # Make a deep copy to avoid mutating input
    matrix = [row[:] for row in rows]
    num_rows = len(matrix)
    num_cols = len(matrix[0])
    
    rank = 0
    pivot_row = 0
    
    for col in range(num_cols):
        if pivot_row >= num_rows:
            break
            
        # Find a pivot in this column from pivot_row downwards
        pivot = -1
        for r in range(pivot_row, num_rows):
            if matrix[r][col] != 0:
                pivot = r
                break
        
        if pivot == -1:
            continue
        
        # Swap pivot row to current pivot_row
        matrix[pivot_row], matrix[pivot] = matrix[pivot], matrix[pivot_row]
        
        # Eliminate all other rows
        pivot_val = matrix[pivot_row][col]
        
        # Compute inverse of pivot_val using binary exponentiation (power 254)
        # inv = pivot_val ^ 254 in GF(2^8)
        inv = _gf_inverse(pivot_val, mul)
        
        # Normalize the pivot row so that the pivot element becomes 1
        # We don't strictly need to normalize if we just use the pivot_val directly,
        # but normalizing makes elimination cleaner.
        # Actually, let's just eliminate without normalizing first row, 
        # and for other rows, multiply by inv * row_val to get the multiplier.
        
        # For the pivot row itself, we can leave it as is or normalize.
        # Let's normalize the pivot row to make subsequent steps easier.
        for c in range(num_cols):
            matrix[pivot_row][c] = mul(matrix[pivot_row][c], inv)
        
        # Now eliminate this column from all other rows
        for r in range(num_rows):
            if r == pivot_row:
                continue
            if matrix[r][col] != 0:
                factor = matrix[r][col]
                # Subtract (xor) factor * pivot_row from row r
                for c in range(num_cols):
                    matrix[r][c] ^= mul(factor, matrix[pivot_row][c])
        
        pivot_row += 1
        rank += 1
    
    return rank

def _gf_inverse(val, mul):
    if val == 0:
        raise ValueError("Cannot invert zero")
    # Compute val^254 using binary exponentiation
    # 254 in binary is 11111110
    # We can use square-and-multiply
    result = 1
    base = val
    exponent = 254
    
    while exponent > 0:
        if exponent & 1:
            result = mul(result, base)
        base = mul(base, base)
        exponent >>= 1
    
    return result
