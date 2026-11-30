def forbidden_at(j, v, N):
    result = []
    for a in range(1, N + 1):
        # Calculate the new position of the original point after inserting (a,a) and cyclically shifting left by a
        # The original point is at position j (0-based)
        # After inserting (a,a), positions >= a shift right by 1
        # Then we cyclically shift left by a, which means position p becomes (p - a) % (N+1)
        
        # First, adjust for insertion: if j >= a, the point moves to j+1, otherwise stays at j
        pos_after_insertion = j + (1 if j >= a else 0)
        
        # Then apply cyclic shift left by a: new position is (pos_after_insertion - a) % (N+1)
        new_pos = (pos_after_insertion - a) % (N + 1)
        
        # Check if this new position equals the value v (after adjusting v for insertion)
        # The value v also needs to be adjusted: if v >= a, it becomes v+1, otherwise stays v
        adjusted_v = v + (1 if v >= a else 0)
        
        if new_pos == adjusted_v:
            result.append(a)
    
    return sorted(result)
