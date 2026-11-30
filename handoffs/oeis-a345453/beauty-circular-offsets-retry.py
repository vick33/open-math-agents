def circular_offsets(indices, values, N):
    m = len(indices)
    if m != len(values):
        raise ValueError("Lengths differ")
    if m == 0:
        raise ValueError("Empty")
    if m > N:
        raise ValueError("Exceed N")
    
    # Check indices are distinct and in 0..N-1
    seen_indices = [False] * N
    for idx in indices:
        if idx < 0 or idx >= N:
            raise ValueError("Index out of range")
        if seen_indices[idx]:
            raise ValueError("Duplicate index")
        seen_indices[idx] = True
    
    # Check values are distinct and in 0..N-1
    seen_values = [False] * N
    for v in values:
        if v < 0 or v >= N:
            raise ValueError("Value out of range")
        if seen_values[v]:
            raise ValueError("Duplicate value")
        seen_values[v] = True
    
    # Check values are strictly increasing
    for i in range(1, m):
        if values[i] <= values[i-1]:
            raise ValueError("Values not strictly increasing")
    
    # Check circular order: successive distances (indices[i]-indices[0]) mod N must be strictly increasing
    b = indices[0]
    prev_dist = -1
    for i in range(m):
        dist = (indices[i] - b) % N
        if dist <= prev_dist:
            raise ValueError("Circular order violated")
        prev_dist = dist
    
    # Compute e_i and f_v
    e = []
    for i in range(m):
        e_i = ((indices[i] - b) % N) - i
        e.append(e_i)
    
    f = []
    for v in range(m):
        f_v = values[v] - v
        f.append(f_v)
    
    return (b, tuple(e), tuple(f))
