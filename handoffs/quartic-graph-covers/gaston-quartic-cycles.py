def cycle_edges(n, edges, k):
    # Build adjacency list with edge indices
    adj = [[] for _ in range(n)]
    for i, (u, v) in enumerate(edges):
        adj[u].append((v, i))
        adj[v].append((u, i))
    
    # Sort adjacency lists by vertex for deterministic traversal
    for i in range(n):
        adj[i].sort(key=lambda x: x[0])
    
    results = set()
    
    def dfs(start, current, path_vertices, path_edges, depth):
        if depth == k:
            # Check if we can close the cycle back to start
            for (neighbor, edge_idx) in adj[current]:
                if neighbor == start:
                    mask = 0
                    for e in path_edges:
                        mask |= (1 << e)
                    mask |= (1 << edge_idx)
                    results.add(mask)
                    break
            return
        
        for (neighbor, edge_idx) in adj[current]:
            if neighbor == start:
                continue
            if neighbor in path_vertices:
                continue
            # Enforce orientation: only allow vertices greater than start
            # except for the closing edge (handled above)
            if neighbor < start:
                continue
            path_vertices.add(neighbor)
            path_edges.append(edge_idx)
            dfs(start, neighbor, path_vertices, path_edges, depth + 1)
            path_edges.pop()
            path_vertices.remove(neighbor)
    
    for start in range(n):
        dfs(start, start, {start}, [], 1)
    
    return sorted(results)
