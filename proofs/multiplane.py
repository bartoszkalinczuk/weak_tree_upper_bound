"""Relaxed multi-plane game after the first move V(S+1;1,1) and a candidate potential.

Relaxed position: strip heights r_1 >= ... >= r_S (None = full plane), paths alive flag, c free
tokens, size limit M. A true position is covered by it if every alive V(s;x,y) lies in the
first r_s rows of plane s or is one of the c tokens, and paths are alive only if the flag is set
(otherwise the surviving paths are among the tokens).
"""
from treesearch.vgame import lam

INF = None


def G(r, N):
    return (2**r - 1) * (N - 2 * r + 3) - 2 * r


def W(s, r, N):
    return lam(N - s) if r is INF else G(r, N - s)


def final(rs, paths, N):
    for s in range(len(rs), 0, -1):
        N += W(s, rs[s - 1], N)
    return 2 * N if paths else N


def phi(rs, paths, c, M):
    return c + final(rs, paths, M + c) - (M + c)


def rows_tokens(r, x, y):
    """Points of rows y..r (r=INF: all rows) of one plane with first coordinate < x."""
    top = x - 1 if r is INF else min(r, x - 1)
    return sum(x - t for t in range(y, top + 1))


def moves(rs, paths, c, M):
    S = len(rs)
    if c:
        yield "token", rs, paths, c - 1
    if paths:
        for a in range(1, M + 1):
            extra = a - 1
            for s in range(1, S + 1):
                extra += rows_tokens(rs[s - 1], a - s, 1)
            yield ("P", a), tuple(0 for _ in rs), False, c + extra
    for s in range(1, S + 1):
        r = rs[s - 1]
        top = M // 2 if r is INF else r
        for y in range(1, top + 1):
            for x in range(y, M - s - y + 1):
                extra, new = 0, list(rs)
                for t in range(s, S + 1):
                    extra += rows_tokens(rs[t - 1], x, y)
                    new[t - 1] = y - 1 if rs[t - 1] is INF else min(rs[t - 1], y - 1)
                yield ("V", s, x, y), tuple(new), paths, c + extra
