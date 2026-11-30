def shift_masks():
    from itertools import permutations
    results = []
    for perm in permutations(range(4)):
        p0, p1, p2, p3 = perm
        # exactly one p[i] == i
        diag_count = sum(1 for i in range(4) if perm[i] == i)
        # exactly one p[i] == 3 - i
        anti_count = sum(1 for i in range(4) if perm[i] == 3 - i)
        if diag_count == 1 and anti_count == 1:
            results.append(perm)
    return results
