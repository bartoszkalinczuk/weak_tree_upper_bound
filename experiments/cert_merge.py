"""How small can a certificate get? Forward search where positions are merged (unioned) whenever
they agree on a key; any family of supersets is still a valid certificate as long as the
induction closes, at the price of a possibly weaker bound (more levels)."""
import sys
import time

import numpy as np

from treesearch.gpu import embedding_matrix
from treesearch.trees import enumerate_downset, enumerate_trees

u0 = enumerate_trees(8)
path = lambda k: "(" * k + ")" * k
V = lambda s, x, y: "(" * s + path(x) + path(y) + ")" * s


def run(F_strings, cap, key_size, n=3, start=3, max_levels=10**6):
    F = [u0.to_nested(u0.parse(s)) for s in F_strings]
    d = enumerate_downset(cap, 1, F)
    _, U = embedding_matrix(d)
    Ub = np.unpackbits(U.get().view(np.uint8), axis=1, bitorder="little")[:, : len(d)]
    up = [int.from_bytes(np.packbits(Ub[t], bitorder="little").tobytes(), "little") for t in range(len(d))]
    size = [d.size[t] for t in range(len(d))]
    small = sum(1 << t for t in range(len(d)) if size[t] <= key_size)
    level = {0: (1 << len(d)) - 1}
    k, worst = 0, 1
    while level and k < max_levels:
        limit = start + k + 1 + n
        if limit > cap:
            return None, worst, k  # cap reached: bound not established at this cap
        nxt = {}
        for A in level.values():
            a = A
            while a:
                t = (a & -a).bit_length() - 1
                a &= a - 1
                if size[t] > limit:
                    continue
                B = A & ~up[t]
                kk = B & small
                nxt[kk] = nxt.get(kk, 0) | B
        worst = max(worst, len(nxt))
        level, k = nxt, k + 1
    return k - 1, worst, len(d)


if __name__ == "__main__":
    G = ["(()()())", "((()())())"]
    cases = {"V(1;3,1) [exact 57]": G + [V(1, 3, 1)], "V(2;2,1) [exact 181]": G + [V(2, 2, 1)],
             "V(1;4,1) [exact 233]": G + [V(1, 4, 1)]}
    for name, F in cases.items():
        for ks in (4, 6, 8, 10):
            t = time.time()
            L, worst, nu = run(F, 400, ks)
            print(f"{name}: key = alive trees of size <= {ks}: bound {L}, max {worst} sets/level "
                  f"({time.time() - t:.0f}s)", flush=True)
