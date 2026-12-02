#include <vector>
#include <algorithm>
#include <cstdint>

std::vector<int> pair_next(int k, int R, int C) {
    std::vector<int> result;
    int max_val = (1 << k) - 1;
    
    // Iterate over all possible choices for the new row's column match
    // c represents the index of the old column to match with the new row.
    // If c == -1, it means NONE (no match).
    // Valid c are bits set in C, or -1.
    
    // Collect valid column indices from C
    std::vector<int> valid_cols;
    for (int i = 0; i < k; ++i) {
        if ((C >> i) & 1) {
            valid_cols.push_back(i);
        }
    }
    
    // Add NONE option
    valid_cols.push_back(-1);
    
    // Iterate over all possible choices for the new column's row match
    // r represents the index of the old row to match with the new column.
    // If r == -1, it means NONE (no match).
    // Valid r are bits set in R, or -1.
    
    // Collect valid row indices from R
    std::vector<int> valid_rows;
    for (int i = 0; i < k; ++i) {
        if ((R >> i) & 1) {
            valid_rows.push_back(i);
        }
    }
    
    // Add NONE option
    valid_rows.push_back(-1);
    
    for (int c_idx : valid_cols) {
        for (int r_idx : valid_rows) {
            // Determine if we selected a specific column or NONE
            bool c_is_none = (c_idx == -1);
            int c_val = c_is_none ? -1 : c_idx;
            
            // Determine if we selected a specific row or NONE
            bool r_is_none = (r_idx == -1);
            int r_val = r_is_none ? -1 : r_idx;
            
            // Construct A and B
            // A starts as R, clear bit r_val if selected
            int A = R;
            if (!r_is_none) {
                A &= ~(1 << r_val);
            }
            
            // B starts as C, clear bit c_val if selected
            int B = C;
            if (!c_is_none) {
                B &= ~(1 << c_val);
            }
            
            // Discard if (A|B)&1
            if ((A | B) & 1) {
                continue;
            }
            
            // Shift A, B right one
            A >>= 1;
            B >>= 1;
            
            // Add bit k-1 to A if c is NONE
            if (c_is_none) {
                A |= (1 << (k - 1));
            }
            
            // Add bit k-1 to B if r is NONE
            if (r_is_none) {
                B |= (1 << (k - 1));
            }
            
            // Encode destination as (min(A,B)<<k)|max(A,B)
            int min_ab = std::min(A, B);
            int max_ab = std::max(A, B);
            int encoded = (min_ab << k) | max_ab;
            
            result.push_back(encoded);
        }
    }
    
    return result;
}
