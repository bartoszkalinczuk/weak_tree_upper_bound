"""Independent re-check of every GPU structure computation used in the proofs: for each forbidden
set F and size bound N, the list of allowed trees from treesearch.trees.enumerate_downset and the
GPU embedding matrix are compared with proofs/certcheck.py (own generator) + proofs/cert/certcheck.c
(own embedding test). Also re-checks that the 97 three-tree openings cover all openings."""
import itertools
import time

import numpy as np

from proofs.certcheck import matrix
from treesearch.gpu import embedding_matrix
from treesearch.hybrid import _s, openings
from treesearch.trees import enumerate_downset, enumerate_trees

u0 = enumerate_trees(8)


def compare(F, N):
    Fn = [u0.to_nested(u0.parse(s)) for s in F]
    d = enumerate_downset(N, 1, Fn)
    _, U = embedding_matrix(d)
    G = np.unpackbits(U.get().view(np.uint8), axis=1, bitorder="little")[:, : len(d)].astype(bool)
    names, M = matrix(F, N)
    gpu_names = [d.canon(t) for t in range(len(d))]
    assert sorted(names) == sorted(gpu_names) and len(names) == len(gpu_names), (F, N, "tree lists differ")
    pos = {s: i for i, s in enumerate(names)}
    perm = np.array([pos[s] for s in gpu_names])
    assert (M[np.ix_(perm, perm)] == G).all(), (F, N, "embedding matrices differ")
    return len(d)


if __name__ == "__main__":
    t0 = time.time()
    ops, _ = openings(3, 3)
    names = [[_s(t) for t in F] for F in ops]
    inst = [(["(()()())", "((()())())"], 22)]
    inst += [(F, 24) for F in names if F[0] == "(()()())" and F[1] != "((()())())"]
    inst += [(F, 20) for F in names if F[0] != "(()()())"]
    inst += [(["(()()())", "(((()())))", T3], 22) for T3 in ["((()())(()))", "(((())())())", "((((()))()))", "(((())(())))"]]
    inst += [(["(()()())", "((())(()))", T3], 22) for T3 in ["(((())())())", "(((()()))())", "(((()())()))"]]
    total = sum(compare(F, N) for F, N in inst)
    print(f"{len(inst)} instances, {total} trees: tree lists and embedding matrices agree")

    # every bad 3-tree opening (|T_k| <= k + 3) is dominated by one of the 97 listed openings, with
    # alive sets compared on all trees up to 6 vertices (valid since every played tree is in there)
    names6, M6 = matrix([], 6)
    sz = [s.count("(") for s in names6]
    idx = {s: i for i, s in enumerate(names6)}
    def alive(seq):
        a = np.ones(len(names6), bool)
        for t in seq:
            a &= ~M6[t]
        return a
    listed = [alive([idx[s] for s in F]) for F in names]
    n_open = 0
    for t1 in range(len(names6)):
        if sz[t1] > 4:
            continue
        for t2 in range(len(names6)):
            if sz[t2] > 5 or M6[t1, t2]:
                continue
            for t3 in range(len(names6)):
                if sz[t3] > 6 or M6[t1, t3] or M6[t2, t3]:
                    continue
                n_open += 1
                a = alive([t1, t2, t3])
                assert any((a & ~b).sum() == 0 for b in listed), (names6[t1], names6[t2], names6[t3])
    print(f"all {n_open} three-tree openings are dominated by the 97 listed ones ({time.time() - t0:.0f}s)")
