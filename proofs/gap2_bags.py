"""Generic bound for the non-Giroux openings starting with (()()()) (independent components).

Relaxed game: every component of proofs/check_components.py is independent (cross-component kills
ignored, paths are a ray with offset 0, finite leftovers are free tokens). Its schedule potential
satisfies the Bellman inequality move by move (merge lemma, quadrant.md) because each move only
touches its own component and satisfies "removed length >= 1 + tokens" there (plane theorem for
triangles, quadrant row/column/open inequalities, rays). treesearch.bagbound bounds that potential.
"""
from treesearch.bagbound import CAP, bag_bound
from treesearch.families import component_members
from treesearch.hybrid import _s, openings

MAIN = 3 * 2**48 - 8


def comps_of(F):
    comps, _ = component_members(F, 30)
    return [("ray", 0) if k == "paths" else (k, v) for k, v, _ in comps]


if __name__ == "__main__":
    ops, _ = openings(3, 3)
    unsettled, n = [], 0
    for F in ops:
        names = tuple(_s(t) for t in F)
        if names[0] != "(()()())" or names[1] == "((()())())":
            continue
        n += 1
        b = bag_bound(comps_of(F), 7)
        total = 3 + b - 7
        if total >= MAIN:
            unsettled.append(names)
        else:
            print(f"ok {total:>18,}  {' '.join(names)}")
    print(f"{n - len(unsettled)} of {n} settled; not settled by the generic bound:")
    for u in unsettled:
        print("   ", " ".join(u))
