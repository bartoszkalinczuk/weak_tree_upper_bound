"""Stage A by profiles, with sound merging, combined with the stage-B bound.

A stage-A position is described exactly by its alive sets: F3 row y alive for p < B[y]; F4 row r
alive for r <= p < D[r]; ray alive for x < Ex (INF = full). Positions at the same level with the same
key (numbers of full F3 rows / full F3 columns / full F4 rows, ray full?) are replaced by their union
(elementwise max): every real position is contained in a tracked one, successors of a subset are
contained in successors of the superset, and the stage-B bound only grows with the alive sets.
Levels stop at 58 = the exact maximal stage-A length (proofs/last_stageA.py).
"""
INF = 10**9
Y = 72
MAIN = 3 * 2**48 - 8


def key(B, D, Ex):
    a = next((i for i, v in enumerate(B) if v < INF), Y)
    b = min(B) - 1 if min(B) < INF else Y
    f = next((i for i, v in enumerate(D) if v < INF), Y)
    return (a, min(b, Y), f, Ex >= INF)


def play(B, D, Ex, e):
    B, D = list(B), list(D)
    if e[0] == "F3":
        p0, y0 = e[1], e[2]
        for y in range(y0, Y + 1):
            B[y - 1] = min(B[y - 1], p0)
        for r in range(1, Y + 1):
            if r >= y0 - 1:
                D[r - 1] = min(D[r - 1], p0)
            if r >= p0:
                D[r - 1] = min(D[r - 1], y0 - 1)
    elif e[0] == "F4":
        p0, r0 = e[1], e[2]
        for r in range(r0, Y + 1):
            D[r - 1] = min(D[r - 1], p0)
    else:
        x0 = e[1]
        Ex = min(Ex, x0)
        B = [min(v, x0) for v in B]
        D = [min(v, x0) for v in D]
    return tuple(B), tuple(D), Ex


def legal(B, D, Ex, lim):
    for y in range(1, lim):
        for p in range(1, min(B[y - 1], lim - 3 - y + 1)):
            yield ("F3", p, y)
    for r in range(1, lim):
        for p in range(r, min(D[r - 1], lim - 5 - r + 1)):
            yield ("F4", p, r)
    for x in range(1, min(Ex, lim - 3 + 1)):
        yield ("R", x)


def bound(B, D, Ex, x0, y0, M):
    Bv = lambda y: B[min(y, Y) - 1]
    Dv = lambda r: D[min(r, Y) - 1]
    a = 0
    while a + 1 < y0 and Bv(a + 1) >= INF:
        a += 1
    b = max(0, min(y0 - 2, min(B) - 1))
    f = 0
    while f + 1 <= y0 - 2 and Dv(f + 1) >= INF:
        f += 1
    R = 1 if (Ex >= INF and y0 >= 2) else 0
    tok = sum(max(0, x0 - yy) for yy in range(y0, x0))
    for y in range(a + 1, max(Y, x0) + 2):
        T = Bv(y)
        if y >= y0:
            T = min(T, x0 - 1)
        if y >= x0:
            T = min(T, y0 - 1)
        assert T < INF
        tok += max(0, T - 1 - b)
    for r in range(f + 1, max(Y, x0) + 2):
        Dd = Dv(r)
        if r >= y0 - 1:
            Dd = min(Dd, x0 - 1)
        assert Dd < INF
        tok += max(0, Dd - r)
    if not R:
        top = min(Ex, x0 if y0 == 1 else INF)
        assert top < INF
        tok += max(0, top - 1)
    N = M + tok
    offs = [i + 3 for i in range(1, a + 1)] + [p + 3 for p in range(1, b + 1)]
    offs += [2 * r + 4 for r in range(1, f + 1)] + ([3] if R else [])
    z = N
    for o in sorted(offs):
        z += max(0, z - o)
    for y in range(y0 - 1, 0, -1):
        z += max(0, z - 2 * y)
    return tok + 2 * z - N


def main():
    full = (tuple([INF] * Y), tuple([INF] * Y), INF)
    level = {key(*full): full}
    worst, where = 0, None
    for k in range(0, 59):
        Z = 7 + k  # limit at the next index k + 4 (the plane-1 move)
        for st in level.values():
            for y0 in range(1, (Z - 1) // 2 + 1):
                x0 = Z - 1 - y0
                tot = (k + 4) + bound(*st, x0, y0, Z + 1)
                if tot > worst:
                    worst, where = tot, (k, x0, y0)
        nxt = {}
        for st in level.values():
            for e in legal(*st, Z):
                B, D, Ex = play(*st, e)
                kk = key(B, D, Ex)
                if kk in nxt:
                    B0, D0, E0 = nxt[kk]
                    nxt[kk] = (tuple(map(max, B0, B)), tuple(map(max, D0, D)), max(E0, Ex))
                else:
                    nxt[kk] = (B, D, Ex)
        print(f"level {k}: {len(level)} merged positions, worst total {worst:,}", flush=True)
        level = nxt
        if not level:
            break
    print(f"max bound {worst:,} at {where}; {'<' if worst < MAIN else '>='} {MAIN:,}")


if __name__ == "__main__":
    main()
