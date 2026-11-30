#include <vector>

std::vector<int> legal(const std::vector<int>& q) {
    const int m = static_cast<int>(q.size());
    std::vector<int> bad(m + 1, 0); // indices 0..m; we only use 1..m

    for (int i = 0; i < m; ++i) {
        int v = q[i];
        // delta = (i >= a) - (v >= a), in {-1, 0, 1}
        // For each delta in {-1, 0, 1}, compute a = (i - v + delta) mod (m+1)
        // and verify that delta indeed equals (i >= a) - (v >= a).
        // a must be in [1, m].
        for (int d = -1; d <= 1; ++d) {
            // mathematical modulo: result in [0, m]
            int raw = i - v + d;
            int a = raw % (m + 1);
            if (a < 0) a += (m + 1);
            // a is in [0, m]. Skip a == 0.
            if (a == 0) continue;
            // Verify that d == (i >= a) - (v >= a)
            int actual_d = (i >= a ? 1 : 0) - (v >= a ? 1 : 0);
            if (actual_d == d) {
                bad[a] = 1;
            }
        }
    }

    std::vector<int> result;
    for (int a = 1; a <= m; ++a) {
        if (!bad[a]) result.push_back(a);
    }
    return result;
}
