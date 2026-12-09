"""Survey of all non-dominated 3-tree openings for weak tree(3) other than Giroux's T1, T2."""
import itertools

from treesearch.families import components
from treesearch.hybrid import _s, openings
from treesearch.vgame import lam


def comp_final(kind, off, Z):
    if kind == "tri":
        return Z + lam(Z - off) if Z - off >= 0 else Z
    if kind == "quad":
        return Z + max(0, 2 ** (Z - off) - Z + off - 1) if Z - off >= 2 else Z
    if kind == "ray":
        return Z + max(0, Z - off)
    return Z


def estimate(comps, N=7, cap=2**60):
    tok = sum(o for k, o in comps if k == "tok")
    act = [(k, o) for k, o in comps if k in ("tri", "quad", "ray")]
    best = 0
    for perm in itertools.permutations(act):
        Z = N + tok
        for k, o in perm:
            if Z > 4000:
                Z = cap
                break
            Z = comp_final(k, o, Z)
        best = max(best, Z)
    paths = any(k == "paths" for k, _ in comps)
    return 2 * best if paths else best


GIROUX = ("(()()())", "((()())())")
ops, _ = openings(3, 3)
rows = []
for F in ops:
    names = tuple(_s(t) for t in F)
    if names[:2] == GIROUX:
        continue
    comps = components(F, 30)
    rows.append((estimate(comps), names, comps))
rows.sort(key=lambda r: -r[0])
print(f"{len(rows)} non-Giroux openings")
for est, names, comps in rows[:25]:
    summary = sorted((k, o) for k, o in comps if k != "tok")
    print(f"{est:>22,}  {' '.join(names)}  {summary}  tokens={sum(o for k, o in comps if k == 'tok')}")
