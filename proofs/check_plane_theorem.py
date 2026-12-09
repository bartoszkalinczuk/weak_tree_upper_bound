"""Machine checks for the plane-game theorem (see proofs/plane_game.md).

Symbolic identities are checked with sympy; the relaxed game is also brute-forced on small
instances to make sure the value function Phi really dominates every move.
"""
from functools import lru_cache

import sympy as sp

from treesearch.vgame import lam

N, y, n, d, e, b = sp.symbols("N y n d e b", integer=True)


def G(r, N):
    return (2**r - 1) * (N - 2 * r + 3) - 2 * r


# (1) Greedy decomposition: G(r, N) = Q + G(y-1, N + Q), r = y - 1 + n, Q = moves in rows r..y.
r = y - 1 + n
Q = (2**n - 1) * (N - 2 * r + 3) - 2 * n
assert sp.simplify(sp.expand(G(r, N) - (Q + G(y - 1, N + Q)))) == 0

# (2) Tokens from a move in row y with x = N - y, rows y..r: K = n*d + 3n(n-1)/2, d = N - 2r.
yp = sp.symbols("yp", integer=True)
K = sp.summation(N - y - yp, (yp, y, r))
assert sp.simplify(K - (n * (N - 2 * r) + sp.Rational(3, 2) * n * (n - 1))) == 0

# (3) Q - 1 - K = (2^n - 1 - n) d + h(n), h(n) = 3*2^n - 4 - 2n - 3n(n-1)/2, which is >= 0.
h = 3 * 2**n - 4 - 2 * n - sp.Rational(3, 2) * n * (n - 1)
assert sp.simplify((Q - 1 - K).subs(N, d + 2 * r) - ((2**n - 1 - n) * d + h)) == 0
assert h.subs(n, 1) == 0 and sp.simplify(h.subs(n, n + 1) - h - (3 * 2**n - 2 - 3 * n)) == 0

# (4) First move from the full plane: x = b - y, e = x - y, gives F(e) = 2^((b-e)/2 - 1) h2(e) - b - 3.
T = lambda k: k * (k + 1) / 2
yy = (b - e) / 2
F = 1 + T(e) + G(yy - 1, b + 1 + T(e))
h2 = T(e) + e + 6
assert sp.simplify(F - (2 ** (yy - 1) * h2 - b - 3)) == 0
assert sp.simplify(2 * h2 - h2.subs(e, e + 2) - (e**2 - e + 2) / 2) == 0  # > 0 for all e

# (5) F at e = b mod 2 equals lam(b).
for bb in range(2, 200):
    e0 = bb % 2
    assert sp.Integer(2) ** ((bb - e0) // 2 - 1) * (e0 * (e0 + 1) // 2 + e0 + 6) - bb - 3 == lam(bb), bb


# (6) Brute force: the relaxed game (strip of height r + c free tokens, sizes of tokens ignored)
#     never beats Phi(r, c, M) = c + G(r, M + c) on states with M + c >= 2r.
@lru_cache(maxsize=None)
def relaxed(r, c, M):
    best = c and 1 + relaxed(r, c - 1, M + 1)
    for yv in range(1, r + 1):
        for xv in range(yv, M - yv + 1):
            k = sum(max(0, xv - t) for t in range(yv, r + 1))
            best = max(best, 1 + relaxed(yv - 1, c + k, M + 1))
    return best


for rr in range(0, 4):
    for cc in range(0, 4):
        for MM in range(max(0, 2 * rr - cc), 2 * rr + 6):
            phi = cc + (2**rr - 1) * (MM + cc - 2 * rr + 3) - 2 * rr
            assert relaxed(rr, cc, MM) == phi, (rr, cc, MM, relaxed(rr, cc, MM), phi)

print("all plane-theorem checks passed")
