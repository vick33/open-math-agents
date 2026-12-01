def hall_witness(edges, fixed):
    """
    Determine if a system of distinct representatives (SDR) exists for the edges
    with respect to the fixed set.
    
    edges: list of 2-tuples (u, v) of distinct hashable vertex integers.
    fixed: set of reserved vertices.
    
    Returns None if an SDR exists.
    Returns a tuple of indices of a subfamily violating Hall's condition if not.
    """
    if not edges:
        return None
    parent = {}
    rank = {}

    def find(i):
        if parent[i] != i:
            parent[i] = find(parent[i])
        return parent[i]

    def union(i, j):
        root_i = find(i)
        root_j = find(j)
        if root_i == root_j:
            return
        if rank[root_i] < rank[root_j]:
            parent[root_i] = root_j
        elif rank[root_i] > rank[root_j]:
            parent[root_j] = root_i
        else:
            parent[root_j] = root_i
            rank[root_i] += 1
    for u, v in edges:
        if u not in parent:
            parent[u] = u
            rank[u] = 0
        if v not in parent:
            parent[v] = v
            rank[v] = 0
        union(u, v)
    comp_edges_count = {}
    comp_available_vertices = {}
    for idx, (u, v) in enumerate(edges):
        root = find(u)
        if root not in comp_edges_count:
            comp_edges_count[root] = 0
            comp_available_vertices[root] = set()
        comp_edges_count[root] += 1
    comp_vertices = {}
    for u, v in edges:
        root = find(u)
        if root not in comp_vertices:
            comp_vertices[root] = set()
        comp_vertices[root].add(u)
        comp_vertices[root].add(v)
    for root, vertices in comp_vertices.items():
        available = vertices - fixed
        comp_available_vertices[root] = available
    for root, count in comp_edges_count.items():
        avail_count = len(comp_available_vertices[root])
        if count > avail_count:
            indices = []
            for idx, (u, v) in enumerate(edges):
                if find(u) == root:
                    indices.append(idx)
            return tuple(indices)
    return None
