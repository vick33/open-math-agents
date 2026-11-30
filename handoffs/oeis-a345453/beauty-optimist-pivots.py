def removable_pivots(p):
    n = len(p)
    # Forward rotation: cyclic right shift of the values by p[0]
    # This means the element at index i moves to (i + p[0]) % n
    # Or equivalently, the new permutation q has q[(i + p[0]) % n] = p[i]
    # Let's compute the shifted permutation
    shifted = [0] * n
    for i in range(n):
        shifted[(i + p[0]) % n] = p[i]
    
    # Find fixed points: positions where shifted[i] == i
    fixed_points = [i for i in range(n) if shifted[i] == i]
    
    if len(fixed_points) != 1:
        return None
    
    a = fixed_points[0]
    
    # Create the standardized (n-1)-permutation by deleting position a
    # and lowering each remaining value above a by 1
    q = []
    for i in range(n):
        if i == a:
            continue
        val = shifted[i]
        if val > a:
            val -= 1
        q.append(val)
    
    return (a, tuple(q))
