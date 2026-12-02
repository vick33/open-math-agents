void even_index(const std::vector<std::vector<unsigned>>& rows, unsigned queue_limit,
                std::vector<uint64_t>& offsets, std::vector<unsigned>& labels) {
    const size_t n = rows.size();
    offsets.assign(queue_limit + 1, 0);

    // First pass: count entries per queue.
    for (size_t z = 0; z < n; ++z) {
        const auto& row = rows[z];
        for (unsigned q : row) {
            if (q < queue_limit) {
                ++offsets[q + 1];
            }
        }
    }

    // Prefix sum to get starting offsets.
    for (unsigned q = 0; q < queue_limit; ++q) {
        offsets[q + 1] += offsets[q];
    }

    const uint64_t total = offsets[queue_limit];
    labels.resize(total);

    // Second pass: fill labels in ascending z order per queue.
    // Use a temporary copy of offsets as write cursors.
    std::vector<uint64_t> cursor(queue_limit + 1);
    for (unsigned q = 0; q <= queue_limit; ++q) {
        cursor[q] = offsets[q];
    }

    for (size_t z = 0; z < n; ++z) {
        const auto& row = rows[z];
        for (unsigned q : row) {
            if (q < queue_limit) {
                labels[cursor[q]++] = static_cast<unsigned>(z);
            }
        }
    }
}
