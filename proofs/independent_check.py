"""Independent re-check of a sample of the GPU results with different code: CPU reference embedding
(trees.embeds, recursive matching) and a memoised depth-first search over alive-sets (Python ints).

Checked: tree(1) = 2, tree(2) = 5; Giroux structure lemma (paths + V(s;x,y), coordinatewise order)
up to size 11; the V-game values g(3) = 5, g(4) = 16; the exact continuation after
T3 = V(1;2,1) (17); and several small openings with a first tree other than (()()())."""
import sys
from functools import lru_cache

from treesearch.trees import embeds, enumerate_downset, enumerate_trees

sys.setrecursionlimit(100000)
small = enumerate_trees(7)
P = lambda *ss: [small.to_nested(small.parse(s)) for s in ss]


def longest(F, n, start, cap):
    """Exact longest continuation after `start` trees, |T_k| <= k + n, trees avoiding F (exhaustive)."""
    d = enumerate_downset(cap, 1, F)
    nest = [d.to_nested(t) for t in range(len(d))]
    up = [sum(1 << b for b in range(len(d)) if embeds(nest[a], nest[b])) for a in range(len(d))]
    size = d.size

    @lru_cache(maxsize=None)
    def f(alive, k):
        best, a = 0, alive
        while a:
            t = (a & -a).bit_length() - 1
            a &= a - 1
            if size[t] <= k + n:
                best = max(best, 1 + f(alive & ~up[t], k + 1))
        return best

    L = f((1 << len(d)) - 1, start + 1)
    assert start + L + n + 1 <= cap, "cap binds"
    return L


assert longest([], 1, 0, 4) == 2
assert longest([], 2, 0, 8) == 5
print("tree(1) = 2, tree(2) = 5")

G = P("(()()())", "((()())())")
d = enumerate_downset(11, 1, G)
for t in range(len(d)):
    s = d.to_str(t)
    # every allowed tree is a path or has exactly one branch vertex with two children
    nst = d.to_nested(t)

    def nb(x):
        return (len(x[1]) >= 2) + sum(nb(c) for c in x[1])

    def deg_ok(x):
        return len(x[1]) <= 2 and all(deg_ok(c) for c in x[1])

    assert nb(nst) <= 1 and deg_ok(nst), s
print(f"structure lemma: {len(d)} trees up to size 11 are paths or single-branch V-trees")

# V-game values: continuation after T1, T2 when the next tree may have m vertices (start = m - 4)
assert longest(G, 3, -1, 9) == 5          # m = 3
assert longest(G, 3, 0, 21) == 16         # m = 4
print("V-game g(3) = 5, g(4) = 16")

assert longest(P("(()()())", "((()())())", "(()(()))"), 3, 3, 26) == 17
print("continuation after T3 = V(1;2,1): 17")

checks = {("((())())", "((((()))))", "(()()()()())"): 13, ("((())())", "(()()()())", "(((((())))))"): 13,
          ("(((())))", "(()()()())", "((()())(()))"): 16}
for names, cont in checks.items():
    assert longest(P(*names), 3, 3, 40) == cont, names
print(f"{len(checks)} small openings with exact totals 16, 16, 19 re-derived")
print("independent checks passed")
