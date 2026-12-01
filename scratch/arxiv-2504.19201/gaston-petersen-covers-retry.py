def covers(evens, m):
    evens = sorted(evens)
    full = (1 << m) - 1
    for x, y, z, w in __import__('itertools').combinations_with_replacement(evens, 4):
        t = x ^ y ^ z ^ w
        if t not in evens or t < w:
            continue
        seen = twice = 0
        ok = True
        for mask in (x, y, z, w, t):
            if twice & mask:
                ok = False
                break
            twice |= seen & mask
            seen |= mask
        if ok and twice == full:
            yield (x, y, z, w, t)
