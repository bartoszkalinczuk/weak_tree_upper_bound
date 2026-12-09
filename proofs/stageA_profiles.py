"""Stage A of the last opening, exactly, in the parameter model (no trees, no size cap).

A position is a profile (proofs/last_profiles.py): F3 row y alive for p < B[y], F4 row r alive for
r <= p < D[r], the ray alive for x < Ex. Exact search with dominance (a profile that is
componentwise <= another one at the same level has fewer moves and smaller successors). The levels
form a certificate in the model: every reachable profile lies below a listed one, and nothing is
legal after the last level. Rows beyond Y = 72 never matter: within 58 levels the size limit stays
<= 65. Result: stage A has at most 58 trees (8,230 profiles in all, at most ~300 per level).
"""
import time

import numpy as np

from proofs.last_profiles import INF, Y, legal, play


def vec(st):
    return np.array(st[0] + st[1] + (st[2],), dtype=np.int64)


def prune(states):
    states = sorted(states, key=lambda s: -int(vec(s).sum() % (1 << 62)))
    V = np.array([vec(s) for s in states])
    keep = []
    for i in range(len(states)):
        if keep and (V[keep] >= V[i]).all(axis=1).any():
            continue
        keep.append(i)
    return [states[i] for i in keep]


def search():
    level, levels, k = [(tuple([INF] * Y), tuple([INF] * Y), INF)], [], 0
    while True:
        levels.append(level)
        nxt = {play(*st, e) for st in level for e in legal(*st, 7 + k)}
        if not nxt:
            return levels
        assert 7 + k + 1 <= Y, "rows beyond Y would matter"
        level, k = prune(nxt), k + 1


if __name__ == "__main__":
    t = time.time()
    lv = search()
    print(f"stage A <= {len(lv) - 1} trees: {sum(map(len, lv))} profiles, at most "
          f"{max(map(len, lv))} per level ({time.time() - t:.0f}s)")
    assert len(lv) - 1 == 58
