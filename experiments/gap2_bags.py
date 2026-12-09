"""Bag bounds for all non-Giroux 3-tree openings (independent-component relaxation)."""
from treesearch.bagbound import CAP, bag_bound
from treesearch.families import components
from treesearch.hybrid import _s, openings

MAIN = 3 * 2**48 - 8
ops, _ = openings(3, 3)
fails = []
for F in ops:
    names = tuple(_s(t) for t in F)
    if names[:2] == ("(()()())", "((()())())"):
        continue
    comps = [("ray", 0) if k == "paths" else (k, v) for k, v in components(F, 30)]
    b = bag_bound(comps, 7)  # paths treated as one more independent chain (offset 0)
    total = 3 + b - 7
    status = "ok" if total < MAIN else "FAIL"
    if status == "FAIL":
        fails.append(names)
    print(f"{status:4} {'>cap' if b >= CAP else total:>22}  {' '.join(names)}  {sorted(comps)[:8]}")
print(f"{len(fails)} openings not settled by the bag bound:")
for f in fails:
    print("   ", " ".join(f))
