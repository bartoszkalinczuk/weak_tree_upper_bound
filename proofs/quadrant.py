"""Quadrant family Y = {V(s;x,1)}: (s, x) >= 1, product order, size s + x + o (o = 1 for V(s;x,1)).

Opened Y = (C, Cr, R): column strip (columns s = 1..C, all x) and row strip (rows x = 1..R over
  s > Cr, Cr >= C). Row x at limit Z has length Z - x - o - Cr; column s has length Z - s - o.
  Potential value ymerge(C, Cr, R, Z): best interleaving (DP) of the two top-down chains.
Unopened Y: U(Z) = max over first moves (s0, x0), s0 + x0 + o <= Z, of ymerge(s0-1, s0-1, x0-1, Z + 2).
"""
from functools import lru_cache


@lru_cache(maxsize=None)
def ymerge(C, Cr, R, Z, o=1):
    """Final limit after playing rows R..1 and columns C..1 in the best interleaving.

    All phase maps are increasing, so keeping the maximum at each DP node is optimal."""
    val = {(0, 0): Z}
    for i in range(R + 1):
        for j in range(C + 1):
            if (i, j) == (0, 0):
                continue
            cands = []
            if i:
                z = val[(i - 1, j)]
                cands.append(z + max(0, z - (R - i + 1) - o - Cr))
            if j:
                z = val[(i, j - 1)]
                cands.append(z + max(0, z - (C - j + 1) - o))
            val[(i, j)] = max(cands)
    return val[(R, C)]


@lru_cache(maxsize=None)
def U(Z, o=1):
    best = Z
    for s0 in range(1, Z):
        for x0 in range(1, Z - s0 - o + 1):
            best = max(best, ymerge(s0 - 1, s0 - 1, x0 - 1, Z + 2, o))
    return best


def T(n):
    return n * (n + 1) // 2 if n > 0 else 0


def y_points_below(Y, a, o=1):
    """Points (s, x) of the alive Y-structure with s + x + o < a + o - 1, i.e. s + x <= a - 1 (o=1)."""
    lim = a - 1 - (o - 1)
    if Y is None:
        return T(lim - 1)
    C, Cr, R = Y
    rows = sum(max(0, lim - x - Cr) for x in range(1, R + 1))
    cols = sum(max(0, lim - s) for s in range(1, C + 1))
    return rows + cols


# ---- T3 = V(1;3,2): Y (o=1, unopened) + ray V(s;2,2) (s >= 1, sizes >= 5) + paths ----

def phi132(ray, Y, paths, c, M):
    N = M + c
    Z = 2 * N - 2 if ray else N
    Z = U(Z) if Y is None else ymerge(*Y, Z)
    return c + (2 * Z if paths else Z) - N


def moves132(ray, Y, paths, c, M):
    if c:
        yield "tok", ray, Y, paths, c - 1
    if ray:
        for z in range(5, M + 1):
            yield ("ray", z), False, Y, paths, c + z - 5
    if Y is None:
        for s0 in range(1, M):
            for x0 in range(1, M - s0):
                yield ("Y1", s0, x0), ray, (s0 - 1, s0 - 1, x0 - 1), paths, c
    else:
        C, Cr, R = Y
        for x in range(1, R + 1):
            for s in range(Cr + 1, M - x):
                yield ("row", s, x), ray, (C, Cr, x - 1), paths, c + (R - x + 1) * (s - Cr - 1)
        for s in range(1, C + 1):
            for x in range(1, M - s):
                yield ("col", s, x), ray, (s - 1, Cr, min(R, x - 1)), paths, c + (C - s + 1) * (x - 1)
    if paths:
        for a in range(1, M + 1):
            extra = a - 1 + y_points_below(Y, a) + (max(0, a - 3) if ray else 0)
            yield ("P", a), False, (0, 0, 0), False, c + extra


def scan132(span=6, Rmax=4):
    import itertools
    bad = n = 0
    Ys = [None] + [(C, Cr, R) for C in range(Rmax + 1) for Cr in range(C, Rmax + 1) for R in range(Rmax + 1)]
    for ray, Y, paths, c in itertools.product((True, False), Ys, (True, False), range(3)):
        for M in range(4, 4 + span):
            if Y is None and 2 * (M + c) > 26:
                continue
            if Y is not None and (M + c < Y[2] + 1 + Y[1] or M + c < Y[0] + 1):
                continue  # invariant: every strip row/column is playable at the current limit
            p = phi132(ray, Y, paths, c, M)
            for mv, ray2, Y2, p2, c2 in moves132(ray, Y, paths, c, M):
                n += 1
                if 1 + phi132(ray2, Y2, p2, c2, M + 1) > p:
                    bad += 1
                    if bad <= 6:
                        print("VIOLATION 132", ray, Y, paths, c, M, mv, p, 1 + phi132(ray2, Y2, p2, c2, M + 1))
    print(f"V(1;3,2) model: {n} moves checked, {bad} violations")



# ---- T3 = V(2;2,2): plane 1 (strip r or full) + Q = {V(s;x,1): s >= 2} (o = 2 after s -> s-1) ----
from proofs.multiplane import INF, W, moves as plane_moves, rows_tokens  # noqa: E402


def qmap(Q, Z):
    return U(Z, 2) if Q is None else ymerge(*Q, Z, 2)


def merge_final(r, Q, N, o=2):
    """Best interleaving of plane-1 rows (strip r, or full: height fixed when first entered) with
    the Q structure (unopened: one monotone block; opened: its row and column chains)."""
    from functools import lru_cache

    if Q is None:
        best = 0
        z = qmap(None, N)
        best = max(best, z + W(1, r, z))
        H = (N - 1) // 2 if r is INF else r
        for j in range(0, H + 1):
            z = N
            for yy in range(H, H - j, -1):
                z += max(0, z - 2 * yy)
            z = qmap(None, z)
            for yy in range(H - j, 0, -1):
                z += max(0, z - 2 * yy)
            best = max(best, z)
        return best
    C, Cr, R = Q

    @lru_cache(maxsize=None)
    def go(i, j, k, H, Z):
        # i plane rows played (H = height, None if not entered), j Q-rows, k Q-columns
        outs = []
        Hn = H
        if H is None:
            Hn = (Z - 1) // 2 if r is INF else r
        if i < Hn:
            yy = Hn - i
            outs.append(go(i + 1, j, k, Hn, Z + max(0, Z - 2 * yy)))
        if j < R:
            x = R - j
            outs.append(go(i, j + 1, k, H, Z + max(0, Z - x - o - Cr)))
        if k < C:
            ss = C - k
            outs.append(go(i, j, k + 1, H, Z + max(0, Z - ss - o)))
        return max(outs) if outs else Z

    return go(0, 0, 0, None, N)


def phi222(r, Q, paths, c, M):
    N = M + c
    f = merge_final(r, Q, N)
    return c + (2 * f if paths else f) - N


def moves222(r, Q, paths, c, M):
    if c:
        yield "tok", r, Q, paths, c - 1
    for mv, rs2, paths2, c2 in plane_moves((r, 0, 0), paths, 0, M):
        if mv == "token":
            continue
        if mv[0] == "P":
            a = mv[1]
            yield mv, 0, (0, 0, 0), False, c + c2 + y_points_below(Q, a - 1, 1)
            continue
        _, s, x, y = mv
        if y >= 2:
            yield mv, rs2[0], Q, paths, c + c2
            continue
        if Q is None:
            Q2, extra = (0, 0, x - 1), 0
        else:
            C, Cr, R = Q
            Q2, extra = (0, Cr, min(R, x - 1)), C * (x - 1)
        yield mv, rs2[0], Q2, paths, c + c2 + extra
    if Q is None:
        for s0 in range(1, M):
            for x0 in range(1, M - s0 - 1):
                yield ("Q1", s0, x0), r, (s0 - 1, s0 - 1, x0 - 1), paths, c
    else:
        C, Cr, R = Q
        for x in range(1, R + 1):
            for s in range(Cr + 1, M - x - 1):
                yield ("row", s, x), r, (C, Cr, x - 1), paths, c + (R - x + 1) * (s - Cr - 1)
        for s in range(1, C + 1):
            for x in range(1, M - s - 1):
                yield ("col", s, x), r, (s - 1, Cr, min(R, x - 1)), paths, c + (C - s + 1) * (x - 1)


def scan222(span=6, Rmax=3):
    import itertools
    bad = n = 0
    Qs = [None] + [(C, Cr, R) for C in range(Rmax + 1) for Cr in range(C, Rmax + 1) for R in range(Rmax + 1)]
    for r, Q, paths, c in itertools.product(list(range(4)) + [INF], Qs, (True, False), range(3)):
        for M in range(4, 4 + span):
            N = M + c
            if r is not INF and N < 1 + 2 * r:
                continue
            if Q is not None and (N < Q[2] + 2 + Q[1] or N < Q[0] + 2):
                continue
            if (Q is None or r is INF) and N > 11:
                continue
            p = phi222(r, Q, paths, c, M)
            for mv, r2, Q2, p2, c2 in moves222(r, Q, paths, c, M):
                n += 1
                q = 1 + phi222(r2, Q2, p2, c2, M + 1)
                if q > p:
                    bad += 1
                    if bad <= 6:
                        print("VIOLATION 222", r, Q, paths, c, M, mv, p, q)
    print(f"V(2;2,2) model: {n} moves checked, {bad} violations")


if __name__ == "__main__":
    scan132()
    print("bound after T3 = V(1;3,2):", 3 + phi132(True, None, True, 0, 7))
    scan222()
    print("bound after T3 = V(2;2,2):", 3 + phi222(INF, None, True, 0, 7))
