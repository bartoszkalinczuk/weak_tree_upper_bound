"""Exact values of the parameter-space games behind Giroux's opening, via the GPU searcher.

g(m):      full game on paths + V(s;x,y), next allowed size m (tree(3) = 2 + g(6) for this opening)
lam(b):    one plane (fixed stem): legs (x,y), x>=y>=1, first move needs x+y <= b, budget +1 per move
"""
import sys

from treesearch.gpu import Searcher
from treesearch.params import legs_universe, v_universe


def exact(make, m, cap_max):
    cap = m + 2
    while cap <= cap_max:
        pu = make(cap)
        U = pu.gpu_up()
        seq = Searcher(pu, U, lambda k: min(k + m - 1, cap), dominance=True).run()
        if len(seq) + m <= cap:
            return len(seq), [pu.elems[i] for i in seq]
        cap = len(seq) + m
    return None, None


if __name__ == "__main__":
    which = sys.argv[1]
    if which == "g":
        for m in range(1, 6):
            try:
                L, seq = exact(v_universe, m, 60)
            except MemoryError:
                L = None
            print(f"g({m}) = {L}", flush=True)
            if L is None:
                break
    else:
        for b in range(2, 40):
            L, seq = exact(legs_universe, b, 400)
            print(f"lam({b}) = {L}", flush=True)
            if L is None:
                break
