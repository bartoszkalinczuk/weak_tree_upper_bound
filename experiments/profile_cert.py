"""Profile certificates in the parameter model (no trees, no size cap).

Case: Giroux's T1, T2 and T3 = V(1;4,1). By Lemma 1 (proofs/plane_game.md) the remaining trees are
the six rays R(x,y) = {V(s;x,y) : s >= 1}, 3 >= x >= y >= 1 (size s + x + y), and the paths P(a).
Kills: V(s;x,y) kills V(s';x',y') iff s <= s', x <= x', y <= y'; P(a) kills V(s;x,y) iff a <= s + x,
and P(a') iff a <= a'; a V never kills a path. A position is a profile: for each ray the bound b
(alive stems s < b) and for the paths the bound p (alive a < p); INF = untouched.
"""
import sys
import time

INF = 10**9
RAYS = [(x, y) for x in (1, 2, 3) for y in range(1, x + 1)]


def moves(st, limit):
    b, p = st[:-1], st[-1]
    for i, (x, y) in enumerate(RAYS):
        for s in range(1, min(b[i], limit - x - y + 1)):
            yield ("V", s, x, y)
    for a in range(1, min(p, limit + 1)):
        yield ("P", a)


def play(st, m):
    b, p = list(st[:-1]), st[-1]
    if m[0] == "V":
        _, s, x, y = m
        for i, (x2, y2) in enumerate(RAYS):
            if x2 >= x and y2 >= y:
                b[i] = min(b[i], s)
    else:
        a = m[1]
        for i, (x2, y2) in enumerate(RAYS):
            b[i] = min(b[i], max(1, a - x2))
        p = min(p, a)
    return tuple(b) + (p,)


def leq(a, b):
    return all(u <= v for u, v in zip(a, b))


def prune(states):
    """Drop states dominated (componentwise <=) by another one."""
    states = sorted(set(states), key=lambda s: tuple(-v for v in s))
    kept = []
    for s in states:
        if not any(leq(s, k) for k in kept):
            kept.append(s)
    return kept


def search(start_limit=7, merge_key=None, verbose=False):
    level = [tuple([INF] * len(RAYS)) + (INF,)]
    levels = [level]
    k = 0
    while True:
        limit = start_limit + k
        nxt = set()
        for st in level:
            for m in moves(st, limit):
                nxt.add(play(st, m))
        if not nxt:
            return levels
        if merge_key:
            groups = {}
            for s in nxt:
                kk = merge_key(s)
                groups[kk] = tuple(map(max, groups[kk], s)) if kk in groups else s
            nxt = groups.values()
        level = prune(nxt)
        levels.append(level)
        k += 1
        if verbose and k % 20 == 0:
            print(f"    level {k}: {len(level)} profiles", flush=True)


if __name__ == "__main__":
    for name, key in [("merge by which rays/paths are untouched", lambda s: tuple(v >= INF for v in s)),
                      ("merge by untouched + smallest finite bound", lambda s: (tuple(v >= INF for v in s), min(s))),
                      ("exact (dominance only)", None)][: int(sys.argv[1]) if len(sys.argv) > 1 else 3]:
        t = time.time()
        lv = search(merge_key=key, verbose=True)
        L = len(lv) - 1
        print(f"{name}: bound {L} more trees (total {3 + L}), max {max(map(len, lv))} profiles/level, "
              f"{sum(map(len, lv))} profiles in all ({time.time() - t:.1f}s)", flush=True)
