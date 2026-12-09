"""Schedule potentials for the quadrant cases (proofs/quadrant.md).

F(state, N) = max over schedules of the final limit, where a schedule interleaves:
  * plane 1 rows (strip r, or full: height (Z-1)//2 fixed when first entered); row y: Z -> Z + (Z - 2y)
  * the quadrant Q (offset o): if unopened, an "open" step (+1) choosing (s0, x0) with s0 + x0 + o <= Z,
    which creates rows x0-1..1 (over s > s0-1) and columns s0-1..1; row x: Z -> Z + (Z - x - o - Cr),
    column s: Z -> Z + (Z - s - o)
  * a ray (one step Z -> Z + (Z - 4)), for T3 = V(1;3,2)
Every step map is increasing, so for each discrete state the best final limit is increasing in Z.
Potential: Phi = c + (2 F if paths else F) - (M + c), F evaluated at N = M + c.
"""
from functools import lru_cache

FULL = "full"
NMAX_HEAVY = 7  # unopened quadrant + full plane states above N = 7 are too slow to scan


@lru_cache(maxsize=None)
def _go(o, pr, H, i, q, ray, Z):
    best = Z
    if pr is not None:
        Hn = H if H is not None else ((Z - 1) // 2 if pr == FULL else pr)
        if i < Hn:
            yy = Hn - i
            best = max(best, _go(o, pr, Hn, i + 1, q, ray, Z + max(0, Z - 2 * yy)))
    if q == "U":
        for s0 in range(1, Z):
            for x0 in range(1, Z - s0 - o + 1):
                best = max(best, _go(o, pr, H, i, (s0 - 1, s0 - 1, x0 - 1, 0, 0), ray, Z + 1))
    elif q is not None:
        C, Cr, R, j, k = q
        if j < R:
            x = R - j
            best = max(best, _go(o, pr, H, i, (C, Cr, R, j + 1, k), ray, Z + max(0, Z - x - o - Cr)))
        if k < C:
            s = C - k
            best = max(best, _go(o, pr, H, i, (C, Cr, R, j, k + 1), ray, Z + max(0, Z - s - o)))
    if ray:
        best = max(best, _go(o, pr, H, i, q, False, Z + max(0, Z - 4)))
    return best


def final_limit(plane, Q, ray, N, o):
    """plane: None (absent), an int strip height r, or FULL; Q: None (absent), 'U' (unopened) or (C, Cr, R)."""
    q = Q if Q in (None, "U") else (Q[0], Q[1], Q[2], 0, 0)
    return _go(o, plane, None, 0, q, bool(ray), N)


def phi(plane, Q, ray, paths, c, M, o):
    N = M + c
    f = final_limit(plane, Q, ray, N, o)
    return c + (2 * f if paths else f) - N


def T(n):
    return n * (n + 1) // 2 if n > 0 else 0


def q_points_below(Q, lim):
    """Alive quadrant points (s, x) with s + x <= lim."""
    if Q == "U":
        return T(lim - 1)
    if Q is None:
        return 0
    C, Cr, R = Q
    return sum(max(0, lim - x - Cr) for x in range(1, R + 1)) + sum(max(0, lim - s) for s in range(1, C + 1))


def q_moves(Q, M, o):
    """(label, new Q, tokens) for every quadrant move legal at limit M."""
    if Q == "U":
        for s0 in range(1, M):
            for x0 in range(1, M - s0 - o + 1):
                yield ("open", s0, x0), (s0 - 1, s0 - 1, x0 - 1), 0
    elif Q is not None:
        C, Cr, R = Q
        for x in range(1, R + 1):
            for s in range(Cr + 1, M - x - o + 1):
                yield ("row", s, x), (C, Cr, x - 1), (R - x + 1) * (s - Cr - 1)
        for s in range(1, C + 1):
            for x in range(1, M - s - o + 1):
                yield ("col", s, x), (s - 1, Cr, min(R, x - 1)), (C - s + 1) * (x - 1)


def moves132(Q, ray, paths, c, M):
    if c:
        yield "tok", Q, ray, paths, c - 1
    if ray:
        for z in range(5, M + 1):
            yield ("ray", z), Q, False, paths, c + z - 5
    for lab, Q2, k in q_moves(Q, M, 1):
        yield lab, Q2, ray, paths, c + k
    if paths:
        for a in range(1, M + 1):
            yield ("P", a), None, False, False, c + a - 1 + q_points_below(Q, a - 1) + (max(0, a - 3) if ray else 0)


def moves222(plane, Q, paths, c, M):
    from proofs.multiplane import moves as plane_moves
    if c:
        yield "tok", plane, Q, paths, c - 1
    if plane is not None:
        r = None if plane == FULL else plane
        for mv, rs2, paths2, c2 in plane_moves((r, 0, 0), paths, 0, M):
            if mv == "token":
                continue
            p2 = rs2[0]
            if mv[0] == "P":
                a = mv[1]
                yield mv, None, None, False, c + c2 + q_points_below(Q, a - 2)
                continue
            _, s, x, y = mv
            if y >= 2:
                yield mv, p2, Q, paths, c + c2
            elif Q == "U":
                yield mv, p2, (0, 0, x - 1), paths, c + c2
            elif Q is None:
                yield mv, p2, None, paths, c + c2
            else:
                C, Cr, R = Q
                yield mv, p2, (0, Cr, min(R, x - 1)), paths, c + c2 + C * (x - 1)
    for lab, Q2, k in q_moves(Q, M, 2):
        yield lab, plane, Q2, paths, c + k


def scan(span=5, Rmax=3, cases=("132", "222")):
    import itertools
    Qs = ["U"] + [(C, Cr, R) for C in range(Rmax + 1) for Cr in range(C, Rmax + 1) for R in range(Rmax + 1)]
    for case in cases:
        bad = n = 0
        o = 1 if case == "132" else 2
        others = [(None, r) for r in (True, False)] if case == "132" else [(p, None) for p in [FULL, 0, 1, 2, 3]]
        for (plane, ray), Q, paths, c in itertools.product(others, Qs, (True, False), range(3)):
            for M in range(7, 7 + span):  # positions after T3 always have M >= 7
                N = M + c
                if Q != "U" and (N < Q[2] + o + Q[1] or N < Q[0] + o):
                    continue
                if isinstance(plane, int) and N < 2 * plane:
                    continue
                if (Q == "U" or plane == FULL) and N > NMAX_HEAVY:
                    continue
                p = phi(plane, Q, ray, paths, c, M, o)
                gen = moves132(Q, ray, paths, c, M) if case == "132" else moves222(plane, Q, paths, c, M)
                for mv in gen:
                    n += 1
                    if case == "132":
                        _, Q2, ray2, p2, c2 = mv
                        q = 1 + phi(None, Q2, ray2, p2, c2, M + 1, o)
                    else:
                        _, pl2, Q2, p2, c2 = mv
                        if pl2 is None and mv[0] != "tok" and plane is not None and mv[0][0] != "P":
                            pl2 = 0
                        q = 1 + phi(pl2 if pl2 is not None or mv[0][0] == "P" else plane, Q2, None, p2, c2, M + 1, o)
                    if q > p:
                        bad += 1
                        if bad <= 5:
                            print("VIOLATION", case, plane, Q, ray, paths, c, M, mv[0], p, q)
        print(f"T3 = {'V(1;3,2)' if case == '132' else 'V(2;2,2)'} model: {n} moves checked, {bad} violations", flush=True)


if __name__ == "__main__":
    import sys
    scan(cases=tuple(sys.argv[1:]) or ("132", "222"))
    print("bound after T3 = V(1;3,2):", 3 + phi(None, "U", True, True, 0, 7, 1))
    print("bound after T3 = V(2;2,2):", 3 + phi(FULL, "U", None, True, 0, 7, 2))
