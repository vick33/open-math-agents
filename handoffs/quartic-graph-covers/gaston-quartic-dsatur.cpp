#include <vector>
#include <algorithm>
#include <set>
#include <unordered_set>

std::vector<int> find_three(int n, const std::vector<std::pair<int, int>>& edges) {
    // Build adjacency lists, deduplicate, detect loops
    std::vector<std::unordered_set<int>> adj(n);
    for (const auto& e : edges) {
        int u = e.first, v = e.second;
        if (u < 0 || u >= n || v < 0 || v >= n) continue;
        if (u == v) return {}; // loop makes 3-coloring impossible
        adj[u].insert(v);
        adj[v].insert(u);
    }

    // Convert to sorted vectors for deterministic iteration
    std::vector<std::vector<int>> adjList(n);
    for (int i = 0; i < n; ++i) {
        adjList[i].assign(adj[i].begin(), adj[i].end());
        std::sort(adjList[i].begin(), adjList[i].end());
    }

    std::vector<int> color(n, -1);
    bool found = false;

    // DSATUR backtracking
    // State: color array, set of used colors
    // We track which colors have been used so far (0, 1, 2)
    // At each step, select uncolored vertex with:
      //   1. Fewest available colors (colors not used by colored neighbors)
    //   2. Tie-break: most uncolored neighbors
    // Try every legal previously used color, then at most one new color.

    // Helper: count available colors for vertex v given current coloring
    // Returns the set of colors in {0,1,2} not used by any colored neighbor of v
    auto get_available = [&](int v) -> std::set<int> {
        std::set<int> used_by_neighbors;
        for (int nb : adjList[v]) {
            if (color[nb] != -1) {
                used_by_neighbors.insert(color[nb]);
            }
        }
        std::set<int> available;
        for (int c = 0; c < 3; ++c) {
            if (used_by_neighbors.find(c) == used_by_neighbors.end()) {
                available.insert(c);
            }
        }
        return available;
    };

    // Helper: count uncolored neighbors of v
    auto count_uncolored_neighbors = [&](int v) -> int {
        int cnt = 0;
        for (int nb : adjList[v]) {
            if (color[nb] == -1) ++cnt;
        }
        return cnt;
    };

    // Helper: check if color c is legal for vertex v
    auto is_legal = [&](int v, int c) -> bool {
        for (int nb : adjList[v]) {
            if (color[nb] == c) return false;
        }
        return true;
    };

    // Track which colors have been used globally
    // We'll use a bitmask: bit i set means color i has been used
    int used_mask = 0;

    // Recursive backtracking
    // We need to pass used_mask by reference or recompute. Let's recompute from color array for simplicity,
    // but that's O(n). Better to track it. Since we're doing backtracking, we'll pass it as a parameter.

    // Let's restructure: use a lambda with captures, but C++17 doesn't allow recursive lambdas easily without std::function.
    // We'll use a helper struct or just a recursive function via a lambda with std::function.

    // Actually, let's just write a recursive helper as a local lambda using std::function.
    // But the problem says no external libraries... std::function is in <functional> which is standard.
    // However, to be safe and avoid potential issues, let's use a different approach.

    // We'll implement the backtracking iteratively or use a simple recursive function.
    // Since n <= 160, recursion depth is at most 160, which is fine.

    // Let's define a recursive lambda using a trick: we can't easily do recursive lambdas in C++17 without std::function.
    // Let's just use std::function.

    // Actually, let me reconsider. The problem says "no external libraries" but <functional> is part of the standard library.
    // I'll use std::function for the recursive backtracking.

    // Wait, I can avoid std::function by using a Y-combinator or just writing a separate recursive function.
    // But the function must be standalone. Let me use a local recursive lambda with a workaround.

    // In C++17, we can do:
    // auto dfs = [&](auto&& self, int used_mask) -> bool { ... self(self, new_mask) ... };
    // This works in C++17 with generic lambdas.

    auto dfs = [&](auto&& self, int used_mask) -> bool {
        // Find uncolored vertex with DSATUR heuristic
        int best_v = -1;
        int best_avail = 4; // more than 3
        int best_uncolored = -1;

        for (int v = 0; v < n; ++v) {
            if (color[v] != -1) continue;
            auto avail = get_available(v);
            int avail_count = (int)avail.size();
            int uncolored_count = count_uncolored_neighbors(v);

            // DSATUR: fewest available colors, then most uncolored neighbors
            if (avail_count < best_avail || (avail_count == best_avail && uncolored_count > best_uncolored)) {
                best_avail = avail_count;
                best_uncolored = uncolored_count;
                best_v = v;
            }
        }

        if (best_v == -1) {
            // All vertices colored
            return true;
        }

        auto avail = get_available(best_v);

        // Try every legal previously used color first
        for (int c = 0; c < 3; ++c) {
            if (used_mask & (1 << c)) {
                // Color c has been used before
                if (is_legal(best_v, c)) {
                    color[best_v] = c;
                    if (self(self, used_mask)) {
                        return true;
                    }
                    color[best_v] = -1;
                }
            }
        }

        // Try at most one new color
        for (int c = 0; c < 3; ++c) {
            if (!(used_mask & (1 << c))) {
                // Color c has not been used before
                if (is_legal(best_v, c)) {
                    color[best_v] = c;
                    if (self(self, used_mask | (1 << c))) {
                        return true;
                    }
                    color[best_v] = -1;
                }
                break; // at most one new color
            }
        }

        return false;
    };

    if (dfs(dfs, 0)) {
        return color;
    }

    return {};
}
