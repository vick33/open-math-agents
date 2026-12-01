__global__ void step_rows(int states, int origin, int slot, const unsigned* offsets, const unsigned* edges, const unsigned* prev, unsigned* next, unsigned* output) {
    int s = blockIdx.x * blockDim.x + threadIdx.x;
    if (s >= states) return;
    unsigned sum = 0;
    for (unsigned j = offsets[s]; j < offsets[s + 1]; ++j) {
        sum += prev[edges[j]];
    }
    next[s] = sum % 65521u;
    if (s == origin) {
        output[slot] = prev[s];
    }
}
