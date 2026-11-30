def valid_prime_square(cells, target):
    # Check length
    if len(cells) != 16:
        return False
    
    # Check all elements are positive integers
    for c in cells:
        if not isinstance(c, int) or c <= 0:
            return False
    
    # Check pairwise distinct
    if len(set(cells)) != 16:
        return False
    
    # Check all are prime using trial division
    def is_prime(n):
        if n < 2:
            return False
        if n == 2:
            return True
        if n % 2 == 0:
            return False
        i = 3
        while i * i <= n:
            if n % i == 0:
                return False
            i += 2
        return True
    
    for c in cells:
        if not is_prime(c):
            return False
    
    # Check sums
    # Rows
    for r in range(4):
        row_sum = cells[r*4] + cells[r*4+1] + cells[r*4+2] + cells[r*4+3]
        if row_sum != target:
            return False
    
    # Columns
    for c in range(4):
        col_sum = cells[c] + cells[c+4] + cells[c+8] + cells[c+12]
        if col_sum != target:
            return False
    
    # Diagonals
    diag1 = cells[0] + cells[5] + cells[10] + cells[15]
    if diag1 != target:
        return False
    
    diag2 = cells[3] + cells[6] + cells[9] + cells[12]
    if diag2 != target:
        return False
    
    return True
