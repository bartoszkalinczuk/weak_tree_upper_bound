"""Stage B of the last opening: positions after plane 1's first move.

Higher strips (each row has an index i and an offset o: at limit Z the row adds Z - o moves):
  A: F3 rows y = 1..a (p free), i = y, o = i + 3      B: F3 columns p = 1..b (y free), i = p + 1, o = i + 2
  F4: rows r = 1..f (p >= r free), i = r + 1, o = 2r + 4      R: the ray V(2;x,1), i = 1, o = 3
Plane 1 strip: rows y = 1..r1, o = 2y.  A plane-1 move (x, y) cuts every higher row with i >= y
(at most x - 1 survivors each, made tokens) and plane-1 rows >= y; a move inside a strip cuts that
strip's rows from its own index on. Potential: c + (2F if paths else F) - (M + c), F = best
interleaving of the higher strips, then plane-1 rows top-down.
"""
from functools import lru_cache


@lru_cache(maxsize=None)
def F(a, b, f, R, r1, Z):
    """Exact best final limit: higher chains interleaved (each top-down), then plane-1 rows."""
    @lru_cache(maxsize=None)
    def go(ia, ib, jf, jr, z):
        out = []
        if ia < a:
            out.append(go(ia + 1, ib, jf, jr, z + max(0, z - (a - ia) - 3)))
        if ib < b:
            out.append(go(ia, ib + 1, jf, jr, z + max(0, z - (b - ib) - 3)))
        if jf < f:
            out.append(go(ia, ib, jf + 1, jr, z + max(0, z - 2 * (f - jf) - 4)))
        if jr < R:
            out.append(go(ia, ib, jf, jr + 1, z + max(0, z - 3)))
        if not out:
            for y in range(r1, 0, -1):
                z += max(0, z - 2 * y)
            return z
        return max(out)
    return go(0, 0, 0, 0, Z)


def phi(st, paths, c, M):
    N = M + c
    v = F(*st, N)
    return c + (2 * v if paths else v) - N


def cut(st, x, y):
    """Plane-1 move (x, y): new state and tokens."""
    a, b, f, R, r1 = st
    tok = sum(max(0, x - yy) for yy in range(y, r1 + 1))
    tok += max(0, a - y + 1) * max(0, x - 2)                    # A rows with index >= y
    tok += max(0, b - max(0, y - 2)) * max(0, x - 1)            # B columns with index p+1 >= y
    tok += sum(max(0, x - 1 - r) for r in range(max(1, y - 1), f + 1))  # F4 rows with r + 1 >= y
    tok += (x - 1) if (R and y == 1) else 0
    return (min(a, y - 1), min(b, max(0, y - 2)), min(f, max(0, y - 2)), R if y >= 2 else 0, y - 1), tok


def moves(st, paths, c, M):
    a, b, f, R, r1 = st
    if c:
        yield (st, paths, c - 1)
    for yy in range(1, a + 1):                  # A-row move (p, yy)
        for p in range(1, M - 3 - yy + 1):
            yield ((yy - 1, b, f, R, r1), paths, c + (a - yy + 1) * (p - 1))
    for pp in range(1, b + 1):                  # B-column move (pp, y)
        for y in range(1, M - 3 - pp + 1):
            yield ((a, pp - 1, f, R, r1), paths, c + (b - pp + 1) * (y - 1))
    for r in range(1, f + 1):                   # F4 move (p, r), p >= r
        for p in range(r, M - 5 - r + 1):
            yield ((a, b, r - 1, R, r1), paths, c + sum(max(0, p - rr) for rr in range(r, f + 1)))
    if R:
        for x in range(1, M - 3 + 1):
            yield ((a, b, f, 0, r1), paths, c + x - 1)
    for y in range(1, r1 + 1):                  # plane-1 move (x, y)
        for x in range(y, M - 1 - y + 1):
            st2, tok = cut(st, x, y)
            yield (st2, paths, c + tok)
    if paths:
        for q in range(1, M + 1):               # path P(q): everything left becomes tokens
            tok = q - 1 + a * max(0, q - 3) + b * max(0, q - 2) + sum(max(0, q - 2 - r) for r in range(1, f + 1))
            tok += R * max(0, q - 3) + sum(max(0, q - 1 - y) for y in range(1, r1 + 1))
            yield ((0, 0, 0, 0, 0), False, c + tok)


def invariant(st, N):
    """Reachable stage-B positions: created by plane 1's first move (x0, y0) as
    (y0-1, y0-2, y0-2, [y0>=2], y0-1) at N >= x0 + y0 + 2 >= 2 r1 + 4; every move keeps it."""
    a, b, f, R, r1 = st
    nested = a <= r1 and b + 1 <= r1 and f + 1 <= r1 and R <= r1
    return nested and N >= 2 * r1 + 4 and N >= a + 4 and N >= b + 4 and N >= 2 * f + 5


if __name__ == "__main__":
    import itertools
    bad = n = 0
    for st in itertools.product(range(4), range(4), range(3), range(2), range(4)):
        for paths, c in itertools.product((True, False), range(3)):
            for M in range(7, 12):
                if not invariant(st, M + c):
                    continue
                p = phi(st, paths, c, M)
                for st2, p2, c2 in moves(st, paths, c, M):
                    n += 1
                    if 1 + phi(st2, p2, c2, M + 1) > p:
                        bad += 1
                        if bad <= 5:
                            print("VIOLATION", st, paths, c, M, st2, c2)
    print(f"stage-B scan: {n} moves, {bad} violations")
