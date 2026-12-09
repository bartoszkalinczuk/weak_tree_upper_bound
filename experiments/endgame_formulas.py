"""Exact remaining-length values f(A, m) for small down-sets A of the weak tree(n) game.

m = k + n + 1 is the largest size allowed for the next tree. Values are exact: the GPU search is
exhaustive with dominance pruning and the size cap is raised until it provably does not bind.
"""
from treesearch.hybrid import exact_tail
from treesearch.trees import enumerate_trees

u = enumerate_trees(8)
P = lambda *ss: [u.to_nested(u.parse(s)) for s in ss]
families = {
    "paths only": (P("(()())"), lambda m: m),
    "paths + Y (one branch vertex with a leaf child)": (
        P("(()()())", "((())(()))", "(()(()(())))", "(()(()()))"), lambda m: 2**m - m),
    "A_top = what remains after (()()()) ((())(())) (()(()(())))": (
        P("(()()())", "((())(()))", "(()(()(())))"), None),
}
n = 3
for name, (F, guess) in families.items():
    print(name)
    for m in range(1, 9):
        try:
            L, _ = exact_tail(n, F, m - n - 1, cap_max=140)
        except MemoryError:
            L = None
        if L is None:
            print(f"  m={m}: out of reach")
            break
        g = "" if guess is None else f"  formula {guess(m)} {'OK' if guess(m) == L else 'MISMATCH'}"
        print(f"  m={m}: f={L}{g}", flush=True)
