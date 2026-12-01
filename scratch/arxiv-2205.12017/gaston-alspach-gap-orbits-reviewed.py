def full_gap_orbits(m, s):
    k_min = (m + s) // (s + 1)
    k_max = min(m // 2, (2 * m - 1) // (s + 1))
    if k_min > k_max:
        return

    def least_rotation(gaps):
        k = len(gaps)
        best = None
        for i in range(k):
            rot = gaps[i:] + gaps[:i]
            if best is None or rot < best:
                best = rot
        return tuple(best)

    def period_of(gaps):
        k = len(gaps)
        for p in range(1, k + 1):
            if k % p == 0:
                if all((gaps[i] == gaps[i % p] for i in range(k))):
                    return p
        return k

    def gen_gaps(idx, remaining, count, current, prev_gap):
        if idx == count:
            if remaining == 0:
                if current[-1] + current[0] > s + 1:
                    canon = least_rotation(current)
                    if tuple(current) == canon:
                        p = period_of(canon)
                        orbit_size = m * p // count
                        starts = [0]
                        for i in range(count - 1):
                            starts.append(starts[-1] + canon[i])
                        yield (tuple(starts), orbit_size)
            return
        rem_count = count - idx
        if remaining < rem_count * 2 or remaining > rem_count * (s + 1):
            return
        lo = 2
        hi = s + 1
        if idx > 0:
            lo = max(lo, s + 2 - current[idx - 1])
        if idx == count - 1:
            lo = max(lo, s + 2 - current[0])
        for g in range(lo, hi + 1):
            new_remaining = remaining - g
            new_rem_count = rem_count - 1
            if new_remaining < new_rem_count * 2 or new_remaining > new_rem_count * (s + 1):
                continue
            current.append(g)
            yield from gen_gaps(idx + 1, new_remaining, count, current, g)
            current.pop()
    for k in range(k_min, k_max + 1):
        yield from gen_gaps(0, m, k, [], None)
