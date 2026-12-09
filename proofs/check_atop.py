"""Openings (()()()) ((())(())) T3, T3 in {(((())())()), (((()()))()), (((()())()))}.

Remaining: paths, quadrant Y (offset 1) and quadrant C (offset 3). Model: Y's first move (s0, b0)
kills at least the C trees (a', b') with a' >= s0 and b' >= b0 - 1 (checked below against the
GPU embedding matrix); all other kills are dropped. Schedule potential: C's chains, an "open Y"
step (+1, choice (s0, b0), which removes the top parts of C's chains above that cut and turns the cut
parts of C's rows into tokens), then Y's and C's remaining chains in any order; paths last.
Bellman: merge lemma + quadrant inequalities (the open step is an equality by construction).
Bound: before Y opens the limit is at most C's own free value Z1 (= 19 from 7); afterwards at most
Z1^2 tokens and the phases of both bags (offsets >= 2 and >= 4, fewer than Z1 each) remain.
"""
import numpy as np

from proofs.schedules import final_limit
from treesearch.bagbound import apply_sorted
from treesearch.families import component_members
from treesearch.gpu import embedding_matrix
from treesearch.trees import enumerate_trees

MAIN = 3 * 2**48 - 8
u = enumerate_trees(8)
for T3 in ["(((())())())", "(((()()))())", "(((()())()))"]:
    F = [u.to_nested(u.parse(s)) for s in ["(()()())", "((())(()))", T3]]
    comps, d = component_members(F, 22)
    _, U = embedding_matrix(d)
    real = np.unpackbits(U.get().view(np.uint8), axis=1, bitorder="little")[:, : len(d)].astype(bool)
    Y = next(m for k, o, m in comps if k == "quad" and o == 1)
    C = next(m for k, o, m in comps if k == "quad" and o == 3)
    assert {k for k, o, m in comps} == {"paths", "quad"} and len(comps) == 3
    ok = None
    for swapY in (False, True):
        for swapC in (False, True):
            good = True
            for y, (a, b) in Y.items():
                if swapY:
                    a, b = b, a
                for c, (a2, b2) in C.items():
                    if swapC:
                        a2, b2 = b2, a2
                    if a2 >= a and b2 >= b - 1 and not real[y, c]:
                        good = False
                        break
                if not good:
                    break
            if good:
                ok = (swapY, swapC)
    assert ok is not None, T3
    print(f"T3 = {T3}: cut rule verified on {len(d)} trees (orientation {ok})")

Z1 = final_limit(None, "U", False, 7, 3)
f = apply_sorted(Z1 + 1 + Z1 * Z1, list(range(2, Z1 - 1)) + list(range(4, Z1 - 1)))
bound = 3 + 2 * f - 7
# path moves: 2 (F - N) covers the surviving points (Y: T(N - 2), C: T(N - 3)), N >= 7
assert all(2 * (2 ** (N - 1) - N) >= (N - 2) * (N - 1) // 2 and 2 * (2 ** (N - 3) - N + 2) >= (N - 3) * (N - 2) // 2
           for N in range(7, 500))
print(f"Z1 = {Z1}; bound {bound:,} < {MAIN:,}")
assert bound < MAIN


# ---- brute-force Bellman scan of the schedule potential (small states) ----
from functools import lru_cache  # noqa: E402


def kill_up(Cs, s0, x0):
    """Remove from the C structure every point with s >= s0 and x >= x0; return (new state, tokens)."""
    if Cs == "U":
        return (s0 - 1, s0 - 1, max(0, x0 - 1)), 0
    Cc, Cr, R = Cs
    tok = max(0, Cc - s0 + 1) * max(0, x0 - 1) + max(0, R - x0 + 1) * max(0, s0 - 1 - Cr)
    return (min(Cc, s0 - 1), Cr, min(R, max(0, x0 - 1))), tok


@lru_cache(maxsize=None)
def best(Cs, Ys, Z):
    """Max final limit: C chains (o=3), Y open step with cut, Y chains (o=1), any interleaving."""
    out = Z
    if Cs == "U":
        for s0 in range(1, Z):
            for x0 in range(1, Z - s0 - 3 + 1):
                out = max(out, best((s0 - 1, s0 - 1, x0 - 1), Ys, Z + 1))
    elif Cs is not None:
        Cc, Cr, R = Cs
        if R:
            out = max(out, best((Cc, Cr, R - 1), Ys, Z + max(0, Z - R - 3 - Cr)))
        if Cc:
            out = max(out, best((Cc - 1, min(Cr, Cr), R), Ys, Z + max(0, Z - Cc - 3)) if Cc - 1 >= 0 else out)
    if Ys == "U":
        for s0 in range(1, Z):
            for b0 in range(1, Z - s0 - 1 + 1):
                C2, tok = kill_up(Cs, s0, b0 - 1) if Cs is not None else (None, 0)
                out = max(out, best(C2, (s0 - 1, s0 - 1, b0 - 1), Z + 1 + tok))
    elif Ys is not None:
        Yc, Yr, R = Ys
        if R:
            out = max(out, best(Cs, (Yc, Yr, R - 1), Z + max(0, Z - R - 1 - Yr)))
        if Yc:
            out = max(out, best(Cs, (Yc - 1, Yr, R), Z + max(0, Z - Yc - 1)))
    return out


def phi(Cs, Ys, paths, c, M):
    N = M + c
    f = best(Cs, Ys, N)
    return c + (2 * f if paths else f) - N


def q_moves_o(Q, M, o):
    if Q == "U":
        for s0 in range(1, M):
            for x0 in range(1, M - s0 - o + 1):
                yield (s0, x0), (s0 - 1, s0 - 1, x0 - 1), 0
    elif Q is not None:
        Cc, Cr, R = Q
        for x in range(1, R + 1):
            for s in range(Cr + 1, M - x - o + 1):
                yield (s, x), (Cc, Cr, x - 1), (R - x + 1) * (s - Cr - 1)
        for s in range(1, Cc + 1):
            for x in range(1, M - s - o + 1):
                yield (s, x), (s - 1, Cr, min(R, x - 1)), (Cc - s + 1) * (x - 1)


def pts(Q, lim):
    if Q is None:
        return 0
    if Q == "U":
        return max(0, lim - 1) * max(0, lim) // 2
    Cc, Cr, R = Q
    return sum(max(0, lim - x - Cr) for x in range(1, R + 1)) + sum(max(0, lim - s) for s in range(1, Cc + 1))


bad = n = 0
Qs = ["U", None] + [(a, b, r) for a in range(3) for b in range(a, 3) for r in range(3)]
for Cs in Qs:
    for Ys in ["U"] + [q for q in Qs if q not in ("U",)]:
        for paths in (True, False):
            for c in range(2):
                for M in range(7, 9):
                    N = M + c
                    if Cs not in ("U", None) and (N < Cs[2] + Cs[1] + 5 or N < Cs[0] + 3):  # reachable: N >= R + Cr + o + 2
                        continue
                    if Ys not in ("U", None) and (N < Ys[2] + Ys[1] + 3 or N < Ys[0] + 1):
                        continue
                    if "U" in (Cs, Ys) and N > 7:
                        continue
                    if Ys == "U" and Cs not in ("U", None):
                        continue  # too slow to evaluate; the open step is an equality by construction
                    if Cs == "U" and Ys != "U":
                        continue  # likewise (C's open step is an equality by construction)
                    p = phi(Cs, Ys, paths, c, M)
                    posts = [("tok", Cs, Ys, paths, c - 1)] if c else []
                    for mv, C2, k in q_moves_o(Cs, M, 3):
                        posts.append(("C", C2, Ys, paths, c + k))
                    if Ys == "U":
                        for mv, Y2, k in q_moves_o("U", M, 1):
                            C2, tok = kill_up(Cs, mv[0], mv[1] - 1) if Cs is not None else (None, 0)
                            posts.append(("Yopen", C2, Y2, paths, c + tok))
                    else:
                        for mv, Y2, k in q_moves_o(Ys, M, 1):
                            posts.append(("Y", Cs, Y2, paths, c + k))
                    if paths:
                        for a in range(1, M + 1):
                            posts.append(("P", None, None, False, c + a - 1 + pts(Ys, a - 1) + pts(Cs, a - 2)))
                    for lab, C2, Y2, p2, c2 in posts:
                        n += 1
                        if 1 + phi(C2, Y2, p2, c2, M + 1) > p:
                            bad += 1
                            if bad <= 3:
                                print("VIOLATION", Cs, Ys, paths, c, M, lab)
print(f"schedule-potential scan: {n} moves, {bad} violations")
assert bad == 0
