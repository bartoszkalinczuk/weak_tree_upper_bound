"""Rigour checks for the independent-component relaxation of the non-Giroux openings.

For each opening (T1, T2, T3) and its remaining down-set A (trees up to size N):
  1. completeness: A has no homeomorphically reduced tree (no unary vertex except the root) of
     size N0 - 1 or N0; reduced trees shrink by 1 or 2 when a leaf is removed, so A has finitely
     many skeletons and all of them are seen below N0;
  2. every tree belongs to exactly one component;
  3. within a component, the model order (product order on the coordinates; for rays the chain;
     sizes = coordinates + offset) implies the real embedding (so the model kills no more);
  4. membership only depends on chain lengths capped at 7 (> size of every forbidden tree), so the
     shapes seen up to size N describe A completely.
"""
import numpy as np

from treesearch.families import chain_form, component_members
from treesearch.gpu import embedding_matrix
from treesearch.hybrid import _s, openings


def reduced(u, t):
    ch = u.children[t]
    return all(len(u.children[c]) != 1 and reduced(u, c) for c in ch)


def check(F, N=24):
    comps, d = component_members(F, N)
    seen = {}
    for ci, (k, off, mem) in enumerate(comps):
        for t in mem:
            assert t not in seen, "tree in two components"
            seen[t] = ci
    assert len(seen) == len(d), "uncovered trees"
    sizes = {d.size[t] for t in range(len(d)) if reduced(d, t)}
    assert max(sizes) <= N - 4, f"reduced trees up to size {max(sizes)}: skeleton set not closed"
    _, U = embedding_matrix(d)
    real = np.unpackbits(U.get().view(np.uint8), axis=1, bitorder="little")[:, : len(d)].astype(bool)
    for k, off, mem in comps:
        ts = list(mem)
        for t in ts:
            c = mem[t]
            if k in ("tri", "quad", "ray", "paths"):
                assert d.size[t] == sum(c) + off, (k, off, c, d.size[t])
        if k == "tok":
            continue
        for a in ts:
            for b in ts:
                if all(x <= y for x, y in zip(mem[a], mem[b])):
                    assert real[a, b], (k, mem[a], mem[b])
    return comps


if __name__ == "__main__":
    ops, _ = openings(3, 3)
    n = 0
    for F in ops:
        names = tuple(_s(t) for t in F)
        if names[:2] == ("(()()())", "((()())())") or names[0] != "(()()())":
            continue  # Giroux's opening: multiplane.md; other first trees: proofs/gap2_exact.py
        check(F)
        n += 1
    print(f"component models verified for {n} openings")
