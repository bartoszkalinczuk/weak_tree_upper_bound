"""Parameter-space games: families of trees described by a few chain lengths.

A ParamUniverse is a drop-in replacement for trees.Universe in gpu.Searcher: elements sorted
by size, with the order given by an explicit formula instead of tree embedding.
"""
import itertools

import cupy as cp
import numpy as np


class ParamUniverse:
    def __init__(self, elems, size, leq, max_size):
        elems = sorted((e for e in elems if size(e) <= max_size), key=lambda e: (size(e), e))
        self.elems, self.max_size = elems, max_size
        self.size = [size(e) for e in elems]
        self.index = {e: i for i, e in enumerate(elems)}
        self.level_start = [0] + [int(np.searchsorted(self.size, s, side="right")) for s in range(max_size + 1)]
        self.leq = leq

    def __len__(self):
        return len(self.elems)

    def count_upto(self, s):
        return self.level_start[min(s, self.max_size) + 1]

    def matrix(self):
        """Boolean matrix M[a, b] = elems[a] <= elems[b]."""
        n = len(self)
        return np.array([[self.leq(a, b) for b in self.elems] for a in self.elems], dtype=bool).reshape(n, n)

    def gpu_up(self, M=None):
        """Bit matrix U (rows a, bits b set iff a <= b) as used by gpu.Searcher."""
        M = self.matrix() if M is None else M
        n = len(self)
        W = (n + 31) // 32
        pad = np.zeros((n, W * 32), dtype=bool)
        pad[:, :n] = M
        return cp.asarray(np.packbits(pad, axis=1, bitorder="little").view(np.uint32))


# ---- Family left after (()()()) ((()())()) : paths P(a) and V(s; x, y), x >= y >= 1 ----

def path(k):
    return "(" * k + ")" * k


def v_tree(e):
    if e[0] == "P":
        return path(e[1])
    _, s, x, y = e
    return "(" * s + path(x) + path(y) + ")" * s


def v_size(e):
    return e[1] if e[0] == "P" else e[1] + e[2] + e[3]


def v_leq(e, f):
    if e[0] == "P":
        return e[1] <= (f[1] if f[0] == "P" else f[1] + f[2])
    return f[0] == "V" and e[1] <= f[1] and e[2] <= f[2] and e[3] <= f[3]


def v_elems(N, max_stem=None):
    out = [("P", a) for a in range(1, N + 1)]
    for s in range(1, (max_stem or N) + 1):
        for y in range(1, N):
            for x in range(y, N):
                if s + x + y <= N:
                    out.append(("V", s, x, y))
    return out


def v_universe(N, max_stem=None, paths=True):
    el = [e for e in v_elems(N, max_stem) if paths or e[0] == "V"]
    return ParamUniverse(el, v_size, v_leq, N)


# ---- One plane of V (fixed stem): the two-leg game on (x, y), x >= y >= 1, size x + y ----

def legs_universe(N):
    el = [("L", x, y) for y in range(1, N) for x in range(y, N) if x + y <= N]
    return ParamUniverse(el, lambda e: e[1] + e[2], lambda e, f: e[1] <= f[1] and e[2] <= f[2], N)
