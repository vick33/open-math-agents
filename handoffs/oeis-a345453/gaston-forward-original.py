def optimist_step(p):
    n = len(p)
    if n == 0:
        return p
    # Find positions that are not fixed
    remaining = [i for i in range(n) if p[i] != i]
    if not remaining:
        return p
    # The first remaining position
    first = remaining[0]
    # We need to rotate the letters in 'remaining' positions right
    # just far enough for the letter in the first remaining position to arrive at its home.
    # The letter at position 'first' is p[first]. Its home is p[first].
    # We want to rotate the list of values at positions 'remaining' to the right
    # such that the value p[first] ends up at position p[first].
    # 
    # Let's think about this differently.
    # We have positions: remaining[0], remaining[1], ..., remaining[k-1]
    # We have values: p[remaining[0]], p[remaining[1]], ..., p[remaining[k-1]]
    # We perform a right rotation on these values.
    # A right rotation by r means:
    #   new_value_at_remaining[i] = old_value_at_remaining[(i - r) % k]
    # We want the value p[remaining[0]] (which is at index 0 in the remaining list)
    # to end up at position p[remaining[0]].
    # Let target_pos = p[remaining[0]].
    # We need to find the index j in 'remaining' such that remaining[j] == target_pos.
    # After a right rotation by r, the value originally at index 0 moves to index r.
    # So we need remaining[r] == target_pos.
    # Thus, r is the index of target_pos in the 'remaining' list.
    
    target_pos = p[first]
    # Find index of target_pos in remaining
    r = remaining.index(target_pos)
    
    # Perform right rotation by r on the values at positions 'remaining'
    # Create a list of the current values at these positions
    vals = [p[i] for i in remaining]
    # Right rotate by r
    # Right rotation by r: last r elements move to front
    # vals = [v0, v1, ..., v_{k-1}]
    # Right rotate by r: [v_{k-r}, ..., v_{k-1}, v0, ..., v_{k-r-1}]
    # Using slicing:
    if r == 0:
        new_vals = vals
    else:
        new_vals = vals[-r:] + vals[:-r]
    
    # Build the new permutation
    result = list(p)
    for i, pos in enumerate(remaining):
        result[pos] = new_vals[i]
    return tuple(result)

def optimist_time(p):
    count = 0
    current = p
    while current != tuple(range(len(p))):
        current = optimist_step(current)
        count += 1
    return count
