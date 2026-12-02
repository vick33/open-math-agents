#include <vector>
#include <array>
#include <cstdint>

bool certificate_ok(const std::vector<std::array<int,2>>& edges, const std::vector<uint64_t>& weight, uint32_t p, uint32_t q) {
    if (edges.empty() || weight.empty() || edges.size() != weight.size()) return false;
    if (p == 0 || q == 0) return false;
    
    bool any_nonzero = false;
    for (uint64_t w : weight) {
        if (w != 0) {
            any_nonzero = true;
            break;
        }
    }
    if (!any_nonzero) return false;

    for (size_t i = 0; i < edges.size(); ++i) {
        uint64_t w_i = weight[i];
        unsigned __int128 sum_dest = 0;
        bool valid = true;
        
        for (int j = 0; j < 2; ++j) {
            int dest = edges[i][j];
            if (dest == -1) continue;
            if (dest < 0 || dest >= static_cast<int>(weight.size())) {
                valid = false;
                break;
            }
            sum_dest += weight[static_cast<size_t>(dest)];
        }
        
        if (!valid) return false;
        
        unsigned __int128 lhs = static_cast<unsigned __int128>(q) * sum_dest;
        unsigned __int128 rhs = static_cast<unsigned __int128>(p) * w_i;
        
        if (lhs < rhs) return false;
    }
    
    return true;
}
