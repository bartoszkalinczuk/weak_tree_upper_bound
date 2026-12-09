"""Slow exact checks (run in background): plane game lam(b) for b >= 14 and the m=5 game with 4 planes."""
import time
from functools import partial

from experiments.vgame_exact import exact
from treesearch.params import legs_universe, v_universe
from treesearch.vgame import best_plane_ordered, lam

t = time.time()
pred = best_plane_ordered(5, 4)
L, _ = exact(partial(v_universe, max_stem=4), 5, pred + 7)
print(f"stems<=4 m=5: exact {L} plane-ordered {pred} {time.time() - t:.0f}s", flush=True)
for b in range(14, 18):
    t = time.time()
    L, _ = exact(legs_universe, b, lam(b) + b + 2)
    print(f"lam({b}) exact={L} formula={lam(b)} {time.time() - t:.0f}s", flush=True)
