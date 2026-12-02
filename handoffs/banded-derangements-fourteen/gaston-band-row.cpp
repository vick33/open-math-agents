#include <vector>

std::vector<int> row_next(int k, int mask) {
    std::vector<int> result;
    int width = 2 * k;
    int full_mask = (1 << width) - 1;
    for (int j = 0; j <= width; ++j) {
        if (j == k) continue;
        if (mask & (1 << j)) continue;
        int updated = mask | (1 << j);
        if (!(updated & 1)) continue;
        result.push_back((updated >> 1) & full_mask);
    }
    return result;
}
