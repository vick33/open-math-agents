def coloring(n, edges, k):
    adj = [[] for _ in range(n)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    colors = [-1] * n
    max_color_used = -1

    def solve():
        nonlocal max_color_used
        uncolored = [i for i in range(n) if colors[i] == -1]
        if not uncolored:
            return True
        # Select vertex with highest saturation then degree
        def score(v):
            used = set(colors[u] for u in adj[v] if colors[u] != -1)
            return (-len(used), -len(adj[v]))
        v = min(uncolored, key=score)
        used_colors = set(colors[u] for u in adj[v] if colors[u] != -1)
        limit = min(k, max_color_used + 2)
        for c in range(limit):
            if c not in used_colors:
                colors[v] = c
                if c > max_color_used:
                    max_color_used = c
                if solve():
                    return True
                colors[v] = -1
        return False

    if solve():
        return tuple(colors)
    return None
