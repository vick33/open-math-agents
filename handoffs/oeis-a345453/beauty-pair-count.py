def count_pairs(m):
    count = 0
    for t in range(1, m):
        for a in range(m):
            for b in range(a + 1, m):
                if a == t or b == t:
                    continue
                diff = (b - a) % m
                if diff == t:
                    continue
                diff2 = (a - b) % m
                if diff2 == t:
                    continue
                count += 1
    return count
