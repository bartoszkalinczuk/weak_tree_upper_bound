"""Potentials for positions with planes plus rays V(s; x0, y0), s >= s0 (alternative third trees).

T3 = V(3;2,1): planes 1,2 full + ray V(s;1,1), s >= 3 (killed only by V(t;1,1), t <= 2, and paths).
  Potential (ray alive): c + ck + Final(R(M + c) + ck) - (M + c + ck), R(N) = 2N - 3, where ck counts
  "killer" tokens V(t;1,1); once the ray is gone, ck merges into c (Theorem A potential).
T3 = V(2;3,1): plane 1 full + rays V(s;1,1), V(s;2,1), V(s;2,2), s >= 2 (treated as independent).
  Potential: c + Final(R_k(M + c)) - (M + c), R_k(N) = 2^k (N - 2) + 2 for k alive rays.
Final = plane-ordered limit (proofs/multiplane.final), including the path phase while paths are alive.
"""
import itertools

from proofs.multiplane import INF, final, moves as plane_moves, rows_tokens


def phi321(rs, paths, alive, c, ck, M):
    if not alive:
        return c + ck + final(rs, paths, M + c + ck) - (M + c + ck)
    return c + ck + final(rs, paths, 2 * (M + c) - 3 + ck) - (M + c + ck)


def moves321(rs, paths, alive, c, ck, M):
    if c:
        yield "tok", rs, paths, alive, c - 1, ck
    if ck:
        yield "killer", rs, paths, False, c, ck - 1  # a killer token kills the ray
    if alive:
        for z in range(5, M + 1):  # ray element V(z-2;1,1) of size z; z-5 smaller ones become tokens
            yield ("ray", z), rs, paths, False, c + z - 5, ck
    for mv, rs2, paths2, c2 in plane_moves(rs, paths, 0, M):
        if mv == "token":
            continue
        extra = c2
        if mv[0] == "P":
            a = mv[1]
            yield mv, rs2, paths2, False, c + ck + extra + (max(0, a - 4) if alive else 0), 0
            continue
        _, s, x, y = mv
        if not alive or (x, y) == (1, 1):
            yield mv, rs2, paths2, False, c + ck + extra, 0
            continue
        killers = sum(1 for t in range(s, 3) if y == 1 and x >= 2 and (rs[t - 1] is INF or rs[t - 1] >= 1))
        yield mv, rs2, paths2, True, c + extra - killers, ck + killers


def scan321(R=3, span=7):
    vals = list(range(R + 1)) + [INF]
    key = lambda r: 10**9 if r is INF else r
    bad = n = 0
    for r1, r2 in itertools.product(vals, repeat=2):
        if key(r1) < key(r2):
            continue
        rs = (r1, r2, 0)
        for paths, alive, c, ck in itertools.product((True, False), (True, False), range(3), range(3)):
            if not alive and ck:
                continue
            lo = max([5] + [t + 2 * r - c for t, r in enumerate(rs, 1) if r is not INF])
            for M in range(lo, lo + span):
                if INF in rs and M + c + ck > 13:
                    continue
                p = phi321(rs, paths, alive, c, ck, M)
                for mv, rs2, p2, a2, c2, ck2 in moves321(rs, paths, alive, c, ck, M):
                    n += 1
                    if 1 + phi321(rs2, p2, a2, c2, ck2, M + 1) > p:
                        bad += 1
                        if bad <= 5:
                            print("VIOLATION 321", rs, paths, alive, c, ck, M, mv)
    print(f"V(3;2,1) model: {n} moves checked, {bad} violations")


def phi231(rs, paths, k, c, M):
    N = M + c
    return c + final(rs, paths, 2**k * (N - 2) + 2) - N


def moves231(rs, paths, k, c, M):
    if c:
        yield "tok", rs, paths, k, c - 1
    if k:
        for z in range(4, M + 1):  # element of size z in some ray; at most z - 4 smaller ones
            yield ("ray", z), rs, paths, k - 1, c + z - 4
    for mv, rs2, paths2, c2 in plane_moves(rs, paths, 0, M):
        if mv == "token":
            continue
        if mv[0] == "P":
            a = mv[1]
            yield mv, rs2, paths2, 0, c + c2 + k * max(0, a - 3)
        else:
            yield mv, rs2, paths2, k, c + c2


def scan231(R=4, span=7):
    vals = list(range(R + 1)) + [INF]
    bad = n = 0
    for r1 in vals:
        rs = (r1, 0, 0)
        for paths, k, c in itertools.product((True, False), range(4), range(3)):
            lo = max([4] + ([1 + 2 * r1 - c] if r1 is not INF else []))
            for M in range(lo, lo + span):
                if r1 is INF and 2**k * (M + c) > 70:
                    continue
                p = phi231(rs, paths, k, c, M)
                for mv, rs2, p2, k2, c2 in moves231(rs, paths, k, c, M):
                    n += 1
                    if 1 + phi231(rs2, p2, k2, c2, M + 1) > p:
                        bad += 1
                        if bad <= 5:
                            print("VIOLATION 231", rs, paths, k, c, M, mv)
    print(f"V(2;3,1) model: {n} moves checked, {bad} violations")


if __name__ == "__main__":
    scan321()
    scan231()
    b321 = 3 + phi321((INF, INF, 0), True, True, 0, 0, 7)
    b231 = 3 + phi231((INF, 0, 0), True, 3, 0, 7)
    print("bound after T3 = V(3;2,1):", b321)
    print("bound after T3 = V(2;3,1):", b231)
    print("main line:               ", 3 * 2**48 - 8)
