"""Opening (()()()) (((()()))) ((()())(())): the remaining trees, mapped to Giroux's planes.

Remaining: paths, V(1;x,y), V(2;x,y) and F(p,q) = root with a leaf and a child that branches into
legs p >= q (size 3 + p + q). Map F(p,q) -> V(3;p,q). Claim (checked on all trees up to size N):
  * the map is a size-preserving bijection onto paths + planes 1..3;
  * every comparability of Giroux's order holds in the real order (the real order only has more),
  * except paths: P(a) <= F(p,q) iff a <= p + 2 (Giroux: a <= p + 3).
"""
import numpy as np

from treesearch.families import chain_form, fmt_shape, lengths, shape
from treesearch.gpu import embedding_matrix
from treesearch.params import v_leq
from treesearch.trees import enumerate_downset, enumerate_trees

N = 20
u = enumerate_trees(8)
F = [u.to_nested(u.parse(s)) for s in ["(()()())", "(((()())))", "((()())(()))"]]
d = enumerate_downset(N, 1, F)
_, U = embedding_matrix(d)
real = np.unpackbits(U.get().view(np.uint8), axis=1, bitorder="little")[:, : len(d)].astype(bool)


def g(t):
    cf = chain_form(d, t)
    sh, l = fmt_shape(shape(cf)), lengths(cf)
    if sh == "#":
        return ("P", l[0])
    if sh == "#<#,#>":
        return ("V", l[0], l[1], l[2])
    assert sh == "#<#<#,#>,#>" and l[:3] == (1, 1, 1), (sh, l)
    return ("V", 3, l[3], l[4])


img = [g(t) for t in range(len(d))]
assert len(set(img)) == len(img)
assert all((e[1] if e[0] == "P" else e[1] + e[2] + e[3]) == d.size[t] for t, e in enumerate(img))
assert {e for e in img if e[0] == "V"} == {("V", s, x, y) for s in (1, 2, 3) for x in range(1, N) for y in range(1, x + 1) if s + x + y <= N}
for a in range(len(d)):
    for b in range(len(d)):
        ea, eb = img[a], img[b]
        if ea[0] == "P" and eb[0] == "V" and eb[1] == 3:
            assert real[a, b] == (ea[1] <= eb[2] + 2)
        elif v_leq(ea, eb):
            assert real[a, b], (ea, eb)
print(f"opening (()()()) (((()()))) ((()())(())): mapping checked on {len(d)} trees")

# Theorem A applies verbatim except for path moves: P(a) now leaves the plane-3 points with
# x <= a - 3 (instead of a - 4). Path-move inequality: 2 * (plane moves) + N >= a + tokens.
import itertools  # noqa: E402

import sympy as sp  # noqa: E402

from proofs.multiplane import INF, W, rows_tokens  # noqa: E402
from treesearch.vgame import lam  # noqa: E402

r, dd = sp.symbols("r d", integer=True, nonnegative=True)
# finite plane-3 strip: tokens <= r d + (3 r^2 + r)/2, so 2Q - tokens = (2^(r+1) - 2 - r) d + c'(r)
c2 = 6 * 2**r - 6 - 4 * r - (3 * r**2 + r) / 2
assert all(c2.subs(r, k) >= 0 for k in range(1, 300))
# full plane 3: 2 lam(L) >= T(L) for L >= 4 (positions after T3 have Z >= N >= 7)
assert all(2 * lam(L) >= L * (L + 1) // 2 for L in range(4, 2000))


def path_tokens(rs, a):
    tok = a - 1
    for s in (1, 2, 3):
        shift = s - 1 if s == 3 else s  # plane 3 is killed by P(a) only when a <= x + 2
        tok += rows_tokens(rs[s - 1], a - shift, 1)
    return tok


bad = n = 0
vals = list(range(0, 5)) + [INF]
key = lambda v: 10**9 if v is INF else v
for rs in itertools.product(vals, repeat=3):
    if any(key(rs[i]) < key(rs[i + 1]) for i in range(2)):
        continue
    for c in range(3):
        lo = max([7] + [t + 2 * v - c for t, v in enumerate(rs, 1) if v is not INF])
        for M in range(lo, lo + 6):
            if rs.count(INF) >= 2 and M + c > 9 or INF in rs and M + c > 13:
                continue
            N = M + c
            Z = N
            for s in (3, 2, 1):
                Z += W(s, rs[s - 1], Z)
            phi = c + 2 * Z - N
            for a in range(1, M + 1):
                n += 1
                if 1 + c + path_tokens(rs, a) > phi:
                    bad += 1
print(f"modified path moves: {n} checked, {bad} violations")
assert bad == 0
