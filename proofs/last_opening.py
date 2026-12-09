"""The last open opening (()()()) (((()()))) (((())(())))): parameter model of the remaining trees.

Families (sizes): paths P(a) (a); plane 1 V(1;x,y), x >= y >= 1 (1 + x + y); F3(p, y) = root with a
leg y and a child branching into (p, 1) (3 + p + y); F4(p, r), p >= r = root with two children
branching into (p, 1) and (r, 1) (5 + p + r); the ray R(x) = V(2;x,1) (3 + x).
leq() is checked to equal the real embedding order on all remaining trees up to size N.
"""
import numpy as np

from treesearch.families import chain_form, fmt_shape, lengths, shape
from treesearch.gpu import embedding_matrix
from treesearch.trees import enumerate_downset, enumerate_trees


def size(e):
    k = e[0]
    return {"P": lambda: e[1], "V1": lambda: 1 + e[1] + e[2], "F3": lambda: 3 + e[1] + e[2],
            "F4": lambda: 5 + e[1] + e[2], "R": lambda: 3 + e[1]}[k]()


def leq(a, b):
    ka, kb = a[0], b[0]
    if ka == "P":
        depth = {"P": lambda: b[1], "V1": lambda: 1 + b[1], "F3": lambda: max(2 + b[1], 1 + b[2]),
                 "F4": lambda: 2 + b[1], "R": lambda: 2 + b[1]}[kb]()
        return a[1] <= depth
    if ka == "V1":
        x, y = a[1], a[2]
        if kb == "V1":
            return x <= b[1] and y <= b[2]
        if kb == "F3":
            p, yy = b[1], b[2]
            return (x <= p + 1 and y <= yy) or (y <= p + 1 and x <= yy)
        if kb == "F4":
            return x <= b[1] + 1 and y <= b[2] + 1
        if kb == "R":
            return x <= b[1] and y <= 1
        return False
    if ka == "R":
        return (kb == "R" and a[1] <= b[1]) or (kb in ("F3", "F4") and a[1] <= b[1])
    if ka == "F3":
        if kb == "F3":
            return a[1] <= b[1] and a[2] <= b[2]
        if kb == "F4":
            p, yy, p2, r2 = a[1], a[2], b[1], b[2]
            return (p <= p2 and yy <= r2 + 1) or (p <= r2 and yy <= p2 + 1)
        return False
    if ka == "F4":
        return kb == "F4" and a[1] <= b[1] and a[2] <= b[2]
    raise ValueError(a)


def classify(d, t):
    cf = chain_form(d, t)
    sh, l = fmt_shape(shape(cf)), lengths(cf)
    if sh == "#":
        return ("P", l[0])
    if sh == "#<#,#>":
        return ("V1", l[1], l[2]) if l[0] == 1 else ("R", l[1]) if l[0] == 2 and l[2] == 1 else None
    if sh == "#<#<#,#>,#>" and l[0] == 1 and l[2] == 1 and l[4] == 1:
        return ("F3", l[3], l[1])
    if sh == "#<#<#,#>,#<#,#>>" and l[0] == 1 and l[1] == 1 and l[3] == 1 and l[4] == 1 and l[6] == 1:
        return ("F4", max(l[2], l[5]), min(l[2], l[5]))
    return None


if __name__ == "__main__":
    N = 20
    u = enumerate_trees(8)
    F = [u.to_nested(u.parse(s)) for s in ["(()()())", "(((()())))", "(((())(())))"]]
    d = enumerate_downset(N, 1, F)
    els = [classify(d, t) for t in range(len(d))]
    assert None not in els, [d.to_str(t) for t, e in enumerate(els) if e is None][:5]
    assert all(size(e) == d.size[t] for t, e in enumerate(els))
    _, U = embedding_matrix(d)
    real = np.unpackbits(U.get().view(np.uint8), axis=1, bitorder="little")[:, : len(d)].astype(bool)
    bad = [(els[a], els[b]) for a in range(len(d)) for b in range(len(d)) if leq(els[a], els[b]) != real[a, b]]
    print(f"{len(d)} trees, {len(bad)} mismatches", bad[:6])
