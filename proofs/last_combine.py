"""Combine stage A (exhaustive, every non-dominated reachable F3/F4/ray position) with the stage-B
potential at plane 1's first move. For a position (played trees E) and a first plane-1 move (x0, y0):
F3 row y is alive for p < B_y, column p for y < C_p, F4 row r for p < D_r, the ray for x < Ex
(bounds from E; infinity = full). Full rows/columns below the cut become strips, every other alive
tree is a token. Bound on the total: index of the plane-1 move + Phi_B (upper-bounded by running all
higher strip phases in ascending offset order, then plane 1's rows)."""
import cupy as cp

from proofs.last_opening import leq
from proofs.last_stageA import universe
from treesearch.gpu import Searcher

INF = float("inf")
MAIN = 3 * 2**48 - 8


def stage_b_bound(E, x0, y0, M):
    """Phi_B upper bound after the first plane-1 move (x0, y0) at limit M - 1 from position E."""
    f3 = [(e[1], e[2]) for e in E if e[0] == "F3"]
    f4 = [(e[1], e[2]) for e in E if e[0] == "F4"]
    rx = [e[1] for e in E if e[0] == "R"]
    Ex = min(rx + [INF])
    YM = max([x0, y0] + [y for _, y in f3] + [p for p, _ in f3]) + 3

    def Bv(y):  # F3 row y alive for p < Bv(y)
        return min([p for p, yy in f3 if yy <= y] + rx + [INF])

    def colfull(p):
        return all(pe > p for pe, _ in f3) and all(x > p for x in rx)

    a = 0
    while a + 1 < y0 and Bv(a + 1) == INF:
        a += 1
    b = 0
    while b + 1 <= y0 - 2 and colfull(b + 1):
        b += 1

    def Dv(r):  # F4 row r alive for r <= p < Dv(r)
        th = [x for x in rx] + [pe for pe, re in f4 if re <= r]
        th += [pe for pe, ye in f3 if ye <= r + 1] + [ye - 1 for pe, ye in f3 if pe <= r]
        if y0 <= r + 1:
            th.append(x0 - 1)
        return min(th + [INF])

    f = 0
    while f + 1 <= y0 - 2 and Dv(f + 1) == INF:
        f += 1
    R = 1 if (Ex == INF and y0 >= 2) else 0
    tok = sum(max(0, x0 - yy) for yy in range(y0, x0))
    for y in range(a + 1, YM + 1):
        T = Bv(y)
        if y >= y0:
            T = min(T, x0 - 1)
        if y >= x0:
            T = min(T, y0 - 1)
        assert T != INF
        tok += max(0, T - 1 - b)
    assert Bv(YM) <= b + 1 or YM >= x0 and y0 - 1 <= b + 1
    for r in range(f + 1, YM + x0 + 3):
        D = Dv(r)
        assert D != INF
        tok += max(0, D - r)
    if not R:
        tok += max(0, min(Ex, x0 if y0 == 1 else INF) - 1) if min(Ex, x0 if y0 == 1 else INF) != INF else 0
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
    cap = 66
    pu = universe(cap)
    s = Searcher(pu, pu.gpu_up(), lambda k: min(k + 6, cap), dominance=True)
    S = s.initial()
    hist, worst, best_at = [], 0, None
    for level in range(0, 60):
        # sequences of the current frontier
        seqs = []
        for i in range(S.shape[0]):
            seq, idx = [], i
            for par, tid in reversed(hist):
                seq.append(pu.elems[int(tid[idx])])
                idx = int(par[idx])
            seqs.append(seq[::-1])
        Z = 7 + level                     # limit of the next index (= the plane-1 move's index + 3)
        for E in seqs:
            for y0 in range(1, (Z - 1) // 2 + 1):
                x0 = Z - 1 - y0  # the longest leg kills least: the bound is increasing in x0
                if x0 >= y0:
                    tot = (level + 4) + stage_b_bound(E, x0, y0, Z + 1)
                    if tot > worst:
                        worst, best_at = tot, (level, x0, y0, E[:6])
        print(f"level {level}: {len(seqs)} positions, worst total so far {worst:,}", flush=True)
        r = s.step(S, level + 4)
        if r is None:
            break
        S, par, tid = r
        hist.append((cp.asnumpy(par), cp.asnumpy(tid)))
    print("max bound over all positions:", f"{worst:,}", best_at, "<" if worst < MAIN else ">=", f"{MAIN:,}")


if __name__ == "__main__":
    main()
