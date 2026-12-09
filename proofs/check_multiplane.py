"""Machine checks for the multi-plane theorem (proofs/multiplane.md).

Positions after the first move V(4;1,1): planes 1..3 (strip r_t or full), paths flag, c tokens,
limit M.  Phi = c + Final(rs, paths, M + c) - (M + c).  We check every ingredient of the proof that
Phi(pos) >= 1 + Phi(pos after any relaxed move).
"""
import itertools
from fractions import Fraction

import sympy as sp

from proofs.dprime import dprime, check_identity
from proofs.multiplane import INF, final
from treesearch.vgame import lam, plane_ordered

k, r, d, m, L = sp.symbols("k r d m L", integer=True, nonnegative=True)
T = lambda n: n * (n + 1) // 2

# L3: lam(w+2) >= 2 lam(w) + 1 and lam increasing (closed forms, both parities).
lam_even = lambda kk: 6 * 2 ** (kk - 1) - 2 * kk - 3
lam_odd = lambda kk: 2 ** (kk + 2) - 2 * kk - 4
assert sp.simplify(lam_even(k + 1) - 2 * lam_even(k) - 1 - 2 * k) == 0           # = 2k >= 0
assert sp.simplify(lam_odd(k + 1) - 2 * lam_odd(k) - 1 - 2 * k - 1) == 0          # = 2k+1 >= 0
assert all(lam(w + 1) >= lam(w) for w in range(0, 400))
assert sp.simplify(lam_odd(k) - lam_even(k) - (2**k - 1)) == 0                    # even -> odd step
assert sp.simplify(lam_even(k + 1) - lam_odd(k) - (2 ** (k + 1) - 1)) == 0        # odd -> even step

# L2 (plane theorem): lam(A+2) >= 1 + T(A).
assert all(lam(A + 2) >= 1 + T(A) for A in range(0, 400))

# Path move, full planes: 2 lam(L) >= T(L-1); base L <= 6, step valid for L >= 5.
assert all(2 * lam(LL) >= T(LL - 1) for LL in range(1, 7))
assert all(LL * LL - 5 * LL + 2 >= 0 for LL in range(5, 50))
# Path move, finite strips: 2Q - tokens = (2^(r+1) - 2 - r) d + c(r), c(r) >= 0.
c_r = 6 * 2**r - 6 - 4 * r - (3 * r**2 - r) / 2
assert all(c_r.subs(r, rr) >= 0 and 2 ** (rr + 1) - 2 - rr >= 0 for rr in range(1, 200))
assert sp.simplify(c_r.subs(r, r + 1) - c_r - (6 * 2**r - 4 - 3 * r - 1)) == 0      # increments >= 0

# Case A, m >= 4: 2^m >= 2 + 2m + m(m-1)/2.
assert all(2**mm >= 2 + 2 * mm + mm * (mm - 1) // 2 for mm in range(4, 200))

# Case B, N >= 13: a higher plane with top R >= 1 has e = P/2 - kappa >= 2.5.
for RR in (1, 2):
    dmin = 13 - 3 - 2 * RR
    P = (2**RR - 1) * (dmin + 3) - 2 * RR
    assert Fraction(P, 2) - RR >= Fraction(5, 2)
assert all(Fraction(3 * (2**RR - 1) - 2 * RR, 2) - RR >= Fraction(9, 2) for RR in range(3, 200))

# Case B, N <= 12: exhaustive exact check of D' >= 0 (plane s full).
count = 0
for N in range(1, 13):
    for f in (1, 2, 3):
        finite_planes = list(range(f + 1, 4))
        ranges = [range(0, (N - t) // 2 + 1) for t in finite_planes]
        for strips in itertools.product(*ranges):
            if any(strips[i] < strips[i + 1] for i in range(len(strips) - 1)):
                continue
            rs = tuple([INF] * f + list(strips))
            for s in range(1, f + 1):
                for y in range(1, (N - s) // 2 + 1):
                    for x in range(y, N - s - y + 1):
                        assert dprime(rs, s, x, y, N) >= 0, (rs, s, x, y, N)
                        count += 1
print(f"Case B finite region: {count} moves checked")

# The per-plane identity (sign) against the direct potential difference, small cases.
check_identity(vals=(0, 1, 2, 3), span=8)
check_identity(vals=(0, 1, INF), span=3)

# Main line value: T1, T2, T3 = V(4;1,1), then at most Phi((inf,inf,inf), paths, 0, 7) more trees.
best = 3 + final((INF, INF, INF), True, 7) - 7
assert best == 3 * 2**48 - 8 == 2 + plane_ordered(6, 4)[0]
print("main line bound:", best)
print("all multi-plane checks passed")
