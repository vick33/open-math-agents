bool insert_vector(std::array<std::array<int,10>,10>& basis, std::array<int,10> v, int p, const std::vector<int>& inverse) {
    // Find the pivot position: first nonzero coordinate
    int pivot = -1;
    for (int i = 0; i < 10; ++i) {
        if (v[i] != 0) {
            pivot = i;
            break;
        }
    }
    
    // If v is the zero vector, it's linearly dependent
    if (pivot == -1) {
        return false;
    }
    
    // Forward elimination: eliminate v using existing basis vectors
    // Process basis vectors in order of their pivot positions
    for (int k = 0; k < 10; ++k) {
        // Check if basis[k] is non-zero (has a pivot at position k)
        if (basis[k][k] != 1) {
            // This row is either zero or doesn't have pivot at k
            // Since basis is in echelon form, if basis[k][k] != 1, 
            // the row is entirely zero (pivot absent)
            continue;
        }
        
        // If v has a nonzero entry at position k, eliminate it
        if (v[k] != 0) {
            int factor = v[k];
            // Subtract factor * basis[k] from v
            // Only need to process coordinates from k onwards (since basis[k] has zeros before k)
            for (int j = k; j < 10; ++j) {
                v[j] = (v[j] - factor * basis[k][j]) % p;
                if (v[j] < 0) v[j] += p;
            }
        }
    }
    
    // After forward elimination, find the new pivot position
    pivot = -1;
    for (int i = 0; i < 10; ++i) {
        if (v[i] != 0) {
            pivot = i;
            break;
        }
    }
    
    // If v is now the zero vector, it's linearly dependent
    if (pivot == -1) {
        return false;
    }
    
    // Check if basis[pivot] is already occupied (has a pivot at position pivot)
    if (basis[pivot][pivot] == 1) {
        // This pivot position is already taken, so v is linearly dependent
        return false;
    }
    
    // Normalize v so that the pivot entry is 1
    int inv_pivot = inverse[v[pivot]];
    for (int j = pivot; j < 10; ++j) {
        v[j] = (v[j] * inv_pivot) % p;
    }
    
    // Insert v into basis[pivot]
    basis[pivot] = v;
    
    return true;
}
