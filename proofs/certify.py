"""Produce exhaustive-search certificates on the GPU and verify them with the independent checker
(proofs/certcheck.py + proofs/cert/certcheck.c).

  side   the third trees after Giroux's T1, T2 settled by exhaustive search (tree level)
  wide   the 57 non-dominated openings whose first tree is not (()()())
  stageA stage A of the last opening: trees other than paths and V(1;x,y), from limit 7
"""
import sys
import time

import cupy as cp
import numpy as np

from proofs.certcheck import check, is_path, is_v1
from treesearch.gpu import Searcher, embedding_matrix, tree_n_limit
from treesearch.hybrid import _s, exact_tail, openings
from treesearch.trees import enumerate_downset, enumerate_trees

u0 = enumerate_trees(8)
path = lambda k: "(" * k + ")" * k
V = lambda s, x, y: "(" * s + path(x) + path(y) + ")" * s
GIROUX = ["(()()())", "((()())())"]
LAST = ["(()()())", "(((()())))", "(((())(())))"]


def hex_rows(arr):
    a = np.ascontiguousarray(arr, dtype=np.uint32)
    if a.shape[1] % 2:
        a = np.concatenate([a, np.zeros((a.shape[0], 1), np.uint32)], axis=1)
    a64 = a.view(np.uint64)
    return [[format(int(x), "x") for x in row] for row in a64], a64.shape[1]


def certify(F_strings, n=3, start=3, cap=None, stageA=False, cap_max=400):
    F = [u0.to_nested(u0.parse(s)) for s in F_strings]
    if cap is None:
        L, _ = exact_tail(n, F, start, cap_max=cap_max)
        cap = start + L + n + 1
    d = enumerate_downset(cap, 1, F)
    _, U = embedding_matrix(d)
    s = Searcher(d, U, tree_n_limit(n, cap), dominance=True, start=start)
    s.partial_dominance = 4096  # above dominance_max: prune against the 4096 largest states
    universe = [d.canon(t) for t in range(len(d))]
    S0 = None
    if stageA:
        from proofs.certcheck import Pool, parse  # noqa: F401  (shape tests on the strings)
        def kind(str_):
            def p(i):
                kids, i = [], i + 1
                while str_[i] == "(":
                    k, i = p(i)
                    kids.append(k)
                return kids, i + 1
            t = p(0)[0]
            def ispath(k):
                return len(k) == 0 or (len(k) == 1 and ispath(k[0]))
            return ispath(t) or (len(t) == 2 and ispath(t[0]) and ispath(t[1]))
        m = np.array([not kind(x) for x in universe])
        bits = np.zeros(s.W * 32, bool)
        bits[: len(m)] = m
        S0 = cp.asarray(np.packbits(bits, bitorder="little").view(np.uint32).reshape(1, -1))
    levels = s.certificate(S0)
    L = len(levels) - 1
    assert start + L + n + 1 <= cap, "cap binds; rerun with a larger cap"
    lv, W = [], None
    for lev in levels:
        rows, W = hex_rows(lev)
        lv.append(rows)
    mask = hex_rows(cp.asnumpy(S0) if S0 is not None else levels[0])[0][0]
    t = time.time()
    got, msg = check(F_strings, n, start, cap, universe, lv, W, mask, exclude_paths_v1=stageA)
    assert got == L
    return L, sum(len(x) for x in lv), len(universe), time.time() - t, msg


if __name__ == "__main__":
    which = sys.argv[1] if len(sys.argv) > 1 else "side"
    if which == "stageA":
        L, ns, nu, dt, msg = certify(LAST, cap=7 + 58 + 2, stageA=True)
        print(f"stage A of the last opening: at most {L} trees before plane 1 or a path "
              f"(certificate {ns} sets, {nu} trees, checked in {dt:.0f}s: {msg})")
        sys.exit(0)
    if which == "side":
        cases = [GIROUX + [V(*p)] for p in [(1, 2, 1), (1, 3, 1), (2, 2, 1), (1, 4, 1), (1, 2, 2)]]
    else:
        ops, _ = openings(3, 3)
        cases = [[_s(t) for t in F] for F in ops if _s(F[0]) != "(()()())"]
    worst = 0
    for F in cases:
        t0 = time.time()
        L, ns, nu, dt, msg = certify(F)
        worst = max(worst, 3 + L)
        lean = (" [lean: " + msg.split("| lean: ")[1] + "]") if "| lean: " in msg else ""
        print(f"{' '.join(F)}: at most {L} more trees, total {3 + L} "
              f"({ns} sets, {nu} trees; check {dt:.0f}s, all {time.time() - t0:.0f}s){lean}", flush=True)
    print(f"{len(cases)} certificates verified independently; largest total {worst}")
