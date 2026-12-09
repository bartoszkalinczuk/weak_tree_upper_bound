"""Search for long bad tree sequences on the GPU.

Examples:
  python -m treesearch.cli weak --n 3 --cap 9            # exhaustive, capped tree(3)
  python -m treesearch.cli weak --n 3 --cap 13 --beam 20000
  python -m treesearch.cli TREE --labels 3 --cap 6 --beam 5000
"""
import argparse
import time

import cupy as cp

from .gpu import Searcher, TREE_limit, embedding_matrix, tree_n_limit
from .trees import enumerate_trees, is_bad_sequence


def main():
    p = argparse.ArgumentParser()
    p.add_argument("kind", choices=["weak", "TREE"])
    p.add_argument("--n", type=int, default=3, help="offset n for weak tree(n): |T_k| <= k+n")
    p.add_argument("--labels", type=int, default=1)
    p.add_argument("--cap", type=int, required=True, help="max tree size in the universe")
    p.add_argument("--beam", type=int, default=None, help="beam width (default: exhaustive)")
    p.add_argument("--expand", type=int, default=4)
    p.add_argument("--noise", type=float, default=0.0)
    p.add_argument("--seed", type=int, default=0)
    p.add_argument("--log", type=int, default=0)
    p.add_argument("--verify", action="store_true", help="CPU-verify the found sequence")
    a = p.parse_args()

    labels = 1 if a.kind == "weak" else a.labels
    t0 = time.time()
    u = enumerate_trees(a.cap, labels)
    _, U = embedding_matrix(u)
    t1 = time.time()
    print(f"universe: {len(u)} trees (<= {a.cap} vertices, {labels} labels); matrix {t1 - t0:.1f}s", flush=True)
    limit = tree_n_limit(a.n, a.cap) if a.kind == "weak" else TREE_limit(a.cap)
    seq = Searcher(u, U, limit, beam=a.beam, expand=a.expand, noise=a.noise, seed=a.seed).run(log=a.log)
    print(f"length {len(seq)} in {time.time() - t1:.1f}s (mode={'exhaustive' if a.beam is None else f'beam {a.beam}'})")
    n = a.n if a.kind == "weak" else 0
    if a.beam is None and len(seq) + n + 1 <= a.cap:
        print("cap never binds -> this is the exact uncapped value")
    for i, t in enumerate(seq, 1):
        print(f"T{i:<5} |{u.size[t]:>2}| {u.to_str(t)}")
    if a.verify:
        ok = is_bad_sequence([u.to_nested(t) for t in seq], n=a.n if a.kind == "weak" else None)
        print("CPU verification:", "OK" if ok else "FAILED")
    cp.cuda.Device().synchronize()


if __name__ == "__main__":
    main()
