"""Closed forms and plane-ordered strategies for the game left by Giroux's opening.

After (()()()) ((()())()) the usable trees are exactly paths P(a) and V(s;x,y) (stem s, legs
x >= y >= 1), ordered coordinatewise, with P(a) <= V(s;x,y) iff a <= s + x (tests/test_params.py).
"""


def lam(b):
    """Longest bad sequence in one plane (legs x >= y >= 1, size x+y) when the first move may
    have size b and the limit grows by one per move. Exact for b <= 13 (GPU), conjectured beyond."""
    if b < 2:
        return 0
    k, odd = divmod(b, 2)
    return 2 ** (k + 2) - 2 * k - 4 if odd else 6 * 2 ** (k - 1) - 2 * k - 3


def plane_ordered(m, top, paths=True, bottom=1):
    """Play planes s = top, top-1, ..., bottom in isolation, then all paths. m = next allowed size."""
    M, total, trace = m, 0, []
    for s in range(top, bottom - 1, -1):
        L = lam(M - s)
        trace.append((s, M, L))
        M += L
        total += L
    if paths:
        total += M
    return total, M, trace


def best_plane_ordered(m, max_stem=None, paths=True):
    tops = range(1, (max_stem or m) + 1)
    return max(plane_ordered(m, t, paths)[0] for t in tops)


def plane_moves(b):
    """Row elimination achieving lam(b): rows y = b//2 .. 1, in each row x from the largest
    allowed down to y. Yields (x, y); the size limit starts at b and grows by one per move."""
    limit = b
    for y in range(b // 2, 0, -1):
        for x in range(limit - y, y - 1, -1):
            yield x, y
            limit += 1


def strategy(m, top, opening=True):
    """Full explicit sequence (as parameter tuples) for the plane-ordered strategy."""
    seq = [("T1",), ("T2",)] if opening else []
    M = m
    for s in range(top, 0, -1):
        for x, y in plane_moves(M - s):
            seq.append(("V", s, x, y))
            M += 1
    seq += [("P", a) for a in range(M, 0, -1)]
    return seq
