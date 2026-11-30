#include <vector>

std::vector<std::vector<int>> extensions(const std::vector<int>& q) {
    const int m = static_cast<int>(q.size());
    std::vector<std::vector<int>> result;

    for (int a = 1; a <= m; ++a) {
        // Build s of size m+1 by inserting fixed point a at position a.
        // Original indices and values >= a are shifted by +1.
        std::vector<int> s(m + 1);
        for (int i = 0; i < m; ++i) {
            int val = q[i];
            // Lift old index i and old value val by u -> u + (u >= a)
            int new_i = i + (i >= a ? 1 : 0);
            int new_val = val + (val >= a ? 1 : 0);
            s[new_i] = new_val;
        }
        // Insert the fixed point a at position a
        s[a] = a;

        // Define p[i] = s[(i + a) % (m + 1)]
        std::vector<int> p(m + 1);
        for (int i = 0; i < m + 1; ++i) {
            p[i] = s[(i + a) % (m + 1)];
        }

        // Check if p has no fixed point
        bool has_fixed = false;
        for (int i = 0; i < m + 1; ++i) {
            if (p[i] == i) {
                has_fixed = true;
                break;
            }
        }

        if (!has_fixed) {
            result.push_back(std::move(p));
        }
    }

    return result;
}
