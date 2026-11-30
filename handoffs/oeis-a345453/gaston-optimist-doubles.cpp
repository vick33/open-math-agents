#include <vector>
using namespace std;

vector<int> doubling_after(const vector<int>& q) {
    const int n = (int)q.size();
    const long long M = (long long)n + 1;
    vector<int> ans(n + 1, 0);

    // For each a in 1..n, we need to count points (x, y) in the resulting permutation
    // such that x ≡ 2*y (mod M).
    //
    // The construction for a given a:
    // 1. Start with permutation q of 0..n-1.
    // 2. Insert a fixed point a: for old index j, new index j' = j + [j >= a];
    //    for old value v, new value v' = v + [v >= a].
    // 3. Cyclically rotate positions left by a: new position x = (j' - a) mod (n+1).
    //    The new point (0, a) is also present (the inserted fixed point).
    //
    // So for each old pair (j, v) where q[j] = v:
    //   j' = j + [j >= a]
    //   v' = v + [v >= a]
    //   x  = (j' - a) mod (n+1)
    //   y  = v'
    //
    // We need x ≡ 2*y (mod M), i.e.:
    //   (j + [j>=a] - a) ≡ 2*(v + [v>=a]) (mod M)
    //   j - a + [j>=a] - 2*v - 2*[v>=a] ≡ 0 (mod M)
    //   (j - 2*v) - a + ([j>=a] - 2*[v>=a]) ≡ 0 (mod M)
    //   a ≡ (j - 2*v) + ([j>=a] - 2*[v>=a]) (mod M)
    //
    // Let delta = [j>=a] - 2*[v>=a]. The possible values of delta are:
    //   [j>=a] ∈ {0,1}, [v>=a] ∈ {0,1}
    //   delta ∈ {0-0, 0-2, 1-0, 1-2} = {0, -2, 1, -1}
    //
    // So for each old pair (j, v), for each delta in {-2, -1, 0, 1}:
    //   candidate a = (j - 2*v + delta) mod M
    //   If a is in 1..n (i.e., a != 0 mod M, and a != M which is 0 mod M),
    //   check if [j>=a] - 2*[v>=a] == delta. If so, increment ans[a].
    //
    // Also, the new point (0, a): x=0, y=a. Need 0 ≡ 2*a (mod M), i.e., M | 2*a.
    // Since 1 <= a <= n = M-1, this means 2*a is a multiple of M.
    // For each a in 1..n, if (2*a) % M == 0, increment ans[a].

    // Process old pairs
    for (int j = 0; j < n; ++j) {
        long long v = q[j];
        long long base = (j - 2 * v) % M;
        if (base < 0) base += M;

        const int deltas[4] = {-2, -1, 0, 1};
        for (int d = 0; d < 4; ++d) {
            long long cand = (base + (long long)deltas[d]) % M;
            if (cand < 0) cand += M;
            // cand is in [0, M-1]. We need a in 1..n, i.e., cand in 1..M-1.
            if (cand == 0) continue;
            int a = (int)cand;
            // Check the actual indicator
            int ind = (j >= a ? 1 : 0) - 2 * (v >= a ? 1 : 0);
            if (ind == deltas[d]) {
                ans[a]++;
            }
        }
    }

    // Process the new point (0, a) for each a in 1..n
    for (int a = 1; a <= n; ++a) {
        if ((2LL * a) % M == 0) {
            ans[a]++;
        }
    }

    return ans;
}
