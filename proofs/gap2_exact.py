"""Exact (exhaustive GPU) values for non-Giroux 3-tree openings whose first tree is not (()()()).

These allow arbitrarily wide trees, which the chain-length component model does not describe,
but their remaining games are short enough for exhaustive search with the size cap raised until it
provably does not bind (hybrid.exact_tail)."""
import sys
import time

from treesearch.hybrid import _s, exact_tail, openings

ops, _ = openings(3, 3)
todo = [F for F in ops if _s(F[0]) != "(()()())"]
print(f"{len(todo)} openings with T1 != (()()())", flush=True)
worst = 0
for F in todo:
    t = time.time()
    try:
        L, _ = exact_tail(3, F, 3, cap_max=int(sys.argv[1]) if len(sys.argv) > 1 else 700)
    except Exception as e:  # noqa: BLE001
        L = f"error {type(e).__name__}"
    total = None if not isinstance(L, int) else 3 + L
    if isinstance(total, int):
        worst = max(worst, total)
    print(f"{' '.join(_s(x) for x in F)}: total {total}  ({time.time() - t:.1f}s)", flush=True)
print("largest exact total:", worst)
