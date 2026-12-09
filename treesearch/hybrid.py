"""Hybrid search for weak tree(n): exhaustive openings + tail search in the remaining down-set.

After j trees T_1..T_j, the trees still usable form the down-set A = {T : no T_i embeds in T}.
The best continuation depends only on (A, j), so each non-dominated opening is analysed by
enumerating A directly (it is usually very thin) and searching inside it with a large size cap.
"""
import argparse
import time

from .gpu import Searcher, embedding_matrix, tree_n_limit
from .trees import enumerate_downset, enumerate_trees, is_bad_sequence


def openings(n, j):
    u = enumerate_trees(j + n, 1)
    _, U = embedding_matrix(u)
    _, seqs = Searcher(u, U, tree_n_limit(n, j + n), dominance=True).frontier(j)
    return [[u.to_nested(t) for t in s] for s in seqs], u


def growth(F, sizes):
    d = enumerate_downset(max(sizes), 1, F)
    return [d.level_start[s + 1] - d.level_start[s] for s in sizes]


def tail(n, F, cap, beam=None, dominance=True, start=None):
    """Longest continuation after the trees F, within allowed trees of <= cap vertices."""
    j = len(F) if start is None else start
    d = enumerate_downset(cap, 1, F)
    _, U = embedding_matrix(d)
    seq = Searcher(d, U, tree_n_limit(n, cap), beam=beam, dominance=dominance, start=j).run()
    full = list(F) + [d.to_nested(t) for t in seq]
    return len(seq), [d.to_str(t) for t in seq], d, full


def main():
    p = argparse.ArgumentParser()
    p.add_argument("--n", type=int, default=3)
    p.add_argument("--depth", type=int, default=3)
    p.add_argument("--cap", type=int, default=30, help="size cap for tail searches")
    p.add_argument("--beam", type=int, default=20000)
    p.add_argument("--top", type=int, default=10)
    a = p.parse_args()

    t0 = time.time()
    ops, u = openings(a.n, a.depth)
    print(f"{len(ops)} non-dominated openings of length {a.depth} ({time.time() - t0:.1f}s)")
    sizes = list(range(8, 15))
    rows = []
    for F in ops:
        g = growth(F, sizes)
        rows.append((g, F))
    thin = [(g, F) for g, F in rows if g[-1] <= 4 * len(sizes) + g[0]]
    print(f"{len(thin)} openings leave a polynomially growing set (counts at sizes {sizes[0]}..{sizes[-1]})")
    results = []
    for g, F in thin:
        L, seq, d, full = tail(a.n, F, a.cap, beam=a.beam)
        assert is_bad_sequence(full, n=a.n)
        results.append((a.depth + L, g, F, seq))
    results.sort(key=lambda r: -r[0])
    for total, g, F, seq in results[: a.top]:
        names = " ".join(_s(t) for t in F)
        print(f"total {total:>5} | growth {g} | opening {names}")


def _s(t):
    return "(" + "".join(sorted(_s(c) for c in t[1])) + ")"


if __name__ == "__main__":
    main()


def exact_tail(n, F, k, cap0=None, cap_max=80, beam=None):
    """Exact max continuation length f(A, k) for A = trees avoiding F, starting after tree k.

    Raises the size cap until the cap provably does not bind (k + L + n + 1 <= cap).
    Returns (L, cap) or (None, cap) if cap_max was not enough.
    """
    cap = cap0 or k + n + 2
    while cap <= cap_max:
        L, seq, d, full = tail(n, F, cap, beam=beam, start=k)
        if k + L + n + 1 <= cap:
            return L, seq
        cap = k + L + n + 1
    return None, None
