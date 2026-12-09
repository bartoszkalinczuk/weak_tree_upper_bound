"""Openings (()()()) (((()()))) T3 with T3 = (((())())()) or ((((()))())).

Remaining trees (checked below on all trees up to size N against the GPU embedding matrix):
* T3 = (((())())()): paths, V(1;x,y), V(2;x,y) (Giroux planes 1, 2), the ray
  R(y) = root with a leaf and a child that branches into two leaves... written F(1,1,y), size 4 + y,
  and one token. Model: proofs/rays.py (planes + ray with killers V(1;1,1), V(1;2,1), V(2;1,1)),
  except that a path P(a) leaves the ray trees with y <= a - 2.
* T3 = ((((()))())): paths, V(1;x,y), the three rays F(p,q,y), (p,q) in {(1,1),(2,1),(2,2)}
  (sizes y + 2 + p + q), which form a 3-row quadrant strip, and 9 tokens. Model: independent
  components (plane 1, the strip as a chain of rows, paths as a ray, free tokens) with the schedule
  potential of quadrant.md; bound = exact maximum over schedules.
"""
from functools import lru_cache

import numpy as np

from proofs.multiplane import INF
from proofs.rays import moves321, phi321
from treesearch.families import chain_form, fmt_shape, lengths, shape
from treesearch.gpu import embedding_matrix
from treesearch.params import v_leq
from treesearch.trees import enumerate_downset, enumerate_trees
from treesearch.vgame import lam

N = 22
MAIN = 3 * 2**48 - 8
u = enumerate_trees(8)


def real_order(T3):
    F = [u.to_nested(u.parse(s)) for s in ["(()()())", "(((()())))", T3]]
    d = enumerate_downset(N, 1, F)
    _, U = embedding_matrix(d)
    real = np.unpackbits(U.get().view(np.uint8), axis=1, bitorder="little")[:, : len(d)].astype(bool)
    return d, real


def coords(d, t):
    cf = chain_form(d, t)
    sh, l = fmt_shape(shape(cf)), lengths(cf)
    if sh == "#":
        return ("P", l[0])
    if sh == "#<#,#>":
        return ("V", l[0], l[1], l[2])
    if sh == "#<#<#,#>,#>" and l[0] == 1 and l[2] == 1:  # root, leg y, child branching into (p, q)
        return ("R", l[1], l[3], l[4])  # (y, p, q) in the canonical order of lengths()
    return ("T", d.canon(t))


# ---- T3 = (((())())()) ----
d, real = real_order("(((())())()))"[:-1])
cs = [coords(d, t) for t in range(len(d))]
rays = [t for t, c in enumerate(cs) if c[0] == "R"]
toks = [t for t, c in enumerate(cs) if c[0] == "T"]
assert all(cs[t][2:] == (1, 1) for t in rays) and len(toks) == 1
for a in range(len(d)):
    for b in range(len(d)):
        ca, cb = cs[a], cs[b]
        if ca[0] in "PV" and cb[0] in "PV" and v_leq(ca, cb):
            assert real[a, b]
        if ca[0] == "R" and cb[0] == "R" and ca[1] <= cb[1]:
            assert real[a, b]
        if ca[0] == "P" and cb[0] == "R":
            assert real[a, b] == (ca[1] <= max(cb[1] + 1, 3))  # depth of R(y) is max(y + 1, 3)
        if ca[0] == "R" and cb[0] in "PV":
            assert not real[a, b]
killers = [t for t, c in enumerate(cs) if c in (("V", 1, 1, 1), ("V", 1, 2, 1), ("V", 2, 1, 1))]
assert all(real[k, r] for k in killers for r in rays)


# Exact ray model: R = 2(M + c) - 4 (ray trees have sizes >= 5); killers V(1;1,1), V(1;2,1), V(2;1,1).
from proofs.multiplane import final, moves as plane_moves, rows_tokens  # noqa: E402

KILL = {(1, 1, 1), (1, 2, 1), (2, 1, 1)}


def phiA(rs, paths, alive, c, ck, M):
    if not alive:
        return c + ck + final(rs, paths, M + c + ck) - (M + c + ck)
    return c + ck + final(rs, paths, 2 * (M + c) - 4 + ck) - (M + c + ck)


def killer_tokens(rs, s, x, y):
    """Killer trees among the tokens created by the move (x, y) in plane s (rows y.. with x' < x)."""
    k = 0
    for (t, xx, yy) in KILL:
        r = rs[t - 1]
        if t >= s and yy >= y and xx < x and (r is INF or yy <= r):
            k += 1
    return k


def movesA(rs, paths, alive, c, ck, M):
    if c:
        yield "tok", rs, paths, alive, c - 1, ck
    if ck:
        yield "killer", rs, paths, False, c, ck - 1
    if alive:
        for z in range(5, M + 1):
            yield ("ray", z), rs, paths, False, c + z - 5, ck
    for mv, rs2, paths2, c2 in plane_moves(rs, paths, 0, M):
        if mv == "token":
            continue
        if mv[0] == "P":
            a = mv[1]
            yield mv, rs2, paths2, False, c + ck + c2 + (max(0, a - 2) if alive else 0), 0
            continue
        _, s_, x, y = mv
        if not alive or (s_, x, y) in KILL:
            yield mv, rs2, paths2, False, c + ck + c2, 0
            continue
        k = killer_tokens(rs, s_, x, y)
        yield mv, rs2, paths2, True, c + c2 - k, ck + k


bad = n = 0
for r1 in [INF, 0, 1, 2, 3]:
    for r2 in [INF, 0, 1, 2, 3]:
        if r1 is not INF and (r2 is INF or r2 > r1):
            continue
        rs = (r1, r2, 0)
        for paths in (True, False):
            for alive in (True, False):
                for c in range(3):
                    for ck in range(4 if alive else 1):
                        lo = max([7] + [t + 2 * r - c for t, r in enumerate(rs, 1) if r is not INF])
                        for M in range(lo, lo + 5):
                            if INF in rs and M + c + ck > 12:
                                continue
                            p = phiA(rs, paths, alive, c, ck, M)
                            for mv, rs2, p2, a2, c2, ck2 in movesA(rs, paths, alive, c, ck, M):
                                n += 1
                                bad += 1 + phiA(rs2, p2, a2, c2, ck2, M + 1) > p
print(f"T3 = (((())())()): structure checked on {len(d)} trees; {n} relaxed moves, {bad} violations")
assert bad == 0
b1 = 3 + phiA((INF, INF, 0), True, True, 1, 0, 7)
print("   bound:", b1, "<=", MAIN)
assert b1 <= MAIN

# ---- T3 = ((((()))())) ----
d, real = real_order("((((()))()))")
cs = [coords(d, t) for t in range(len(d))]
rows = {(1, 1): 1, (2, 1): 2, (2, 2): 3}
strip = {t: (c[1], rows[c[2:]]) for t, c in enumerate(cs) if c[0] == "R"}
toks = [t for t, c in enumerate(cs) if c[0] == "T" or (c[0] == "V" and c[1] != 1)]
assert set(c[2:] for c in cs if c[0] == "R") == set(rows) and len(toks) == 9
assert all(d.size[t] == y + 3 + x for t, (y, x) in strip.items())
for a in strip:
    for b in strip:
        if strip[a][0] <= strip[b][0] and strip[a][1] <= strip[b][1]:
            assert real[a, b]
for a in range(len(d)):
    for b in range(len(d)):
        if cs[a][0] in "PV" and cs[b][0] in "PV" and cs[a][1] == 1 and cs[b][1] == 1 and v_leq(cs[a], cs[b]):
            assert real[a, b]


@lru_cache(maxsize=None)
def best(H, i, j, Z):
    """Plane 1 (full until entered; H rows) and strip rows 3..1 (j played) interleaved, from limit Z.
    The paths come last (a path P(a) kills every tree of depth >= a); path moves are covered by
    2 (F - N) >= tokens: plane by the path lemma, strip rows by 2(7N - 38) >= 3(N - 2) for N >= 7."""
    out = Z
    Hn = H if H is not None else (Z - 1) // 2
    if i < Hn:
        out = max(out, best(Hn, i + 1, j, Z + max(0, Z - 2 * (Hn - i))))
    if j < 3:
        out = max(out, best(H, i, j + 1, Z + max(0, Z - (3 - j) - 3)))
    return out


assert all(2 * (7 * NN - 38) >= 3 * (NN - 2) for NN in range(7, 1000))
b2 = 3 + 2 * best(None, 0, 0, 7 + 9) - 7
print(f"T3 = ((((()))())): structure checked on {len(d)} trees; bound: {b2} < {MAIN}")
assert b2 < MAIN
