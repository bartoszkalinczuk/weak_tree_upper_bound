"""Inequalities used in proofs/quadrant.md, checked symbolically or on large ranges."""
import sympy as sp

n, l0 = sp.symbols("n l0", integer=True, nonnegative=True)

# Quadrant row / column move: removed top rows (or columns) played first from N have total length
# (2^n - 1)(l0 + 1) - n; tokens are at most n (l0 + n - 2). Difference minus 1:
diff = (2**n - 1) * (l0 + 1) - n - 1 - n * (l0 + n - 2)
assert sp.expand(diff - ((2**n - 1 - n) * l0 + 2**n - n**2 + n - 2)) == 0
assert all(2**k - 1 - k >= 0 and 2**k - k * k + k - 2 >= 0 for k in range(1, 300))

# Plane-1 row-1 move cutting the quadrant's C columns (o = 2): columns start at Z >= N + 1,
# so l0 + 1 >= N - C; tokens C (x - 1) <= C (N - 3); invariant N >= C + 2.
for C in range(1, 60):
    for N in range(C + 2, C + 200):
        assert (2**C - 1) * (N - C) - C >= C * (N - 3)

# Ray move (sizes >= 5): N - 4 >= 1 + (z - 5) for z <= N.  Path move: ray 2(N-4) >= N-3 (N >= 5).
assert all(2 * (N - 4) >= N - 3 for N in range(5, 1000))
# Path move, unopened quadrant: 2 * (moves of the rows-only opening) >= points with s + x <= N.
for o in (1, 2):
    for N in range(7, 400):
        assert 2 * (2 ** (N - o) - N + o - 1) >= N * (N - 1) // 2
print("quadrant inequalities OK")
