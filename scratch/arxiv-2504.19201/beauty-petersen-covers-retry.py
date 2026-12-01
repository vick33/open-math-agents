import itertools

def covers(evens, m):
    evens.sort()
    mask = (1 << m) - 1
    pairs = {}
    for a, b in itertools.combinations_with_replacement(evens, 2):
        once = a ^ b
        twice = a & b
        key = (once, twice)
        if key not in pairs:
            pairs[key] = []
        pairs[key].append((a, b))
    for x, y, z in itertools.combinations_with_replacement(evens, 3):
        if x & y & z:
            continue
        once = x ^ y ^ z
        twice = (x & y) | (x & z) | (y & z)
        target_twice = mask ^ (once | twice)
        key = (once, target_twice)
        if key in pairs:
            for a, b in pairs[key]:
                if b <= x:
                    yield (a, b, x, y, z)
