"""Compare exact GPU values of V-games with few planes against the best plane-ordered strategy."""
from functools import partial

from experiments.vgame_exact import exact
from treesearch.params import v_universe
from treesearch.vgame import best_plane_ordered

for S in (1, 2, 3):
    for m in range(2, 8):
        pred = best_plane_ordered(m, S)
        if pred > 300:
            break
        try:
            L, seq = exact(partial(v_universe, max_stem=S), m, pred + m + 5)
        except Exception as e:
            L = type(e).__name__
        print(f"stems<={S} m={m}: exact {L}  plane-ordered {pred}  {'OK' if L == pred else '<-- DIFFERENT'}", flush=True)
