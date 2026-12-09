"""Exact values (GPU, exhaustive) of the game after alternative third trees T3 = V(s0;x0,y0).

After T1, T2 and T3 the usable trees are the paths and the V's not above T3; the next limit is 7.
"""
import sys

from treesearch.gpu import Searcher
from treesearch.params import ParamUniverse, v_elems, v_leq, v_size


def after(p0):
    def make(cap):
        el = [e for e in v_elems(cap) if not v_leq(p0, e)]
        return ParamUniverse(el, v_size, v_leq, cap)
    return make


def exact(make, m, cap_max):
    cap = m + 2
    while cap <= cap_max:
        pu = make(cap)
        seq = Searcher(pu, pu.gpu_up(), lambda k: min(k + m - 1, cap), dominance=True).run()
        if len(seq) + m <= cap:
            return len(seq)
        cap = len(seq) + m
    return None


for spec in sys.argv[1:]:
    s0, x0, y0 = map(int, spec.split(","))
    L = exact(after(("V", s0, x0, y0)), 7, 400)
    print(f"T3 = V({s0};{x0},{y0}): max continuation {L}, total {None if L is None else 3 + L}", flush=True)
