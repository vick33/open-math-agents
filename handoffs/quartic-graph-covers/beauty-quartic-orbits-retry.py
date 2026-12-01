def edge_orbits(edges, R):
    remaining = set(map(tuple, edges))
    result = []
    while remaining:
        first = min(remaining)
        u, v = first
        orbit = []
        while True:
            remaining.remove(tuple(sorted((u, v))))
            orbit.append((u, v))
            u, v = R[u], R[v]
            if (u, v) == first:
                break
        result.append(orbit)
    return result
