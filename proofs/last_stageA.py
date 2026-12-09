"""Stage A of the last opening: everything before plane 1's first move (and before any path) is a
bad sequence of F3, F4 and ray trees with |T_k| <= k + 3, starting at index 4. Exact maximum length
by exhaustive GPU search in the verified parameter model (proofs/last_opening.py)."""
import time

from proofs.last_opening import leq, size
from treesearch.gpu import Searcher
from treesearch.params import ParamUniverse


def universe(cap):
    el = [("F3", p, y) for p in range(1, cap) for y in range(1, cap) if 3 + p + y <= cap]
    el += [("F4", p, r) for p in range(1, cap) for r in range(1, p + 1) if 5 + p + r <= cap]
    el += [("R", x) for x in range(1, cap) if 3 + x <= cap]
    return ParamUniverse(el, size, leq, cap)


def exact(m=7, cap_max=200):
    cap = m + 4
    while cap <= cap_max:
        pu = universe(cap)
        seq = Searcher(pu, pu.gpu_up(), lambda k: min(k + m - 1, cap), dominance=True).run()
        if len(seq) + m <= cap:
            return len(seq), [pu.elems[i] for i in seq]
        cap = len(seq) + m + 1
    return None, None


if __name__ == "__main__":
    t = time.time()
    L, seq = exact()
    print(f"stage A: longest F3/F4/ray sequence from limit 7 has {L} trees ({time.time() - t:.0f}s)")
    print("   ", seq[:12], "...")
