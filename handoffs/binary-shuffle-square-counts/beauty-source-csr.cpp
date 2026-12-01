void source_csr(unsigned count, const std::vector<std::vector<uint32_t>>& columns, std::vector<uint64_t>& offsets, std::vector<uint32_t>& labels) {
    offsets.assign(count + 1, 0);
    labels.clear();
    if (count == 0 || columns.empty()) return;

    // Pass 1: Count non-empty entries per row
    for (const auto& col : columns) {
        for (uint32_t row : col) {
            offsets[row]++;
        }
    }

    // Compute prefix sums to determine start offsets
    uint64_t total = 0;
    for (unsigned i = 0; i < count; ++i) {
        uint64_t current = offsets[i];
        offsets[i] = total;
        total += current;
    }
    offsets[count] = total;

    // Resize labels
    labels.resize(total);

    // Create cursors for scatter
    std::vector<uint64_t> cursors(count);
    for (unsigned i = 0; i < count; ++i) {
        cursors[i] = offsets[i];
    }

    // Pass 2: Scatter column indices into labels
    for (uint32_t q = 0; q < static_cast<uint32_t>(columns.size()); ++q) {
        for (uint32_t row : columns[q]) {
            labels[cursors[row]] = q;
            cursors[row]++;
        }
    }
}
