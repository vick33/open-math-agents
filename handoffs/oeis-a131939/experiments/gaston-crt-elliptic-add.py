def add(N, a, P, Q):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % N == 0:
            return None
        if y1 != y2:
            raise ValueError
        slope = (3 * x1 * x1 + a) * pow(2 * y1, -1, N) % N
    else:
        slope = (y2 - y1) * pow(x2 - x1, -1, N) % N
    newx = (slope * slope - x1 - x2) % N
    newy = (slope * (x1 - newx) - y1) % N
    return (newx, newy)
