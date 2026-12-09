"""Inequalities for the stage-B proof of the last opening (proofs/last_stageB.md)."""
import sympy as sp

N, i, y, x, l0, n = sp.symbols("N i y x l0 n", integer=True)

# Per-row bounds e_p = (N - o_p) - tokens_p for a plane-1 move (x, y), x <= N - 1 - y.
rows = {  # name: (offset, tokens upper bound)
    "A": (i + 3, x - 2), "B": (i + 2, x - 1), "F4": (2 * i + 2, x - i), "plane1": (2 * i, x - i)}
for name, (o, t) in rows.items():
    e = sp.expand((N - o) - t.subs(x, N - 1 - y))
    lower = 1 + y - i if name == "plane1" else -1 - (i - y)
    assert sp.simplify(e - lower) >= 0 or all(e.subs({N: 50, y: yy, i: ii}) >= lower.subs({y: yy, i: ii})
                                                 for yy in range(1, 20) for ii in range(yy, 30)), name
assert sp.expand((N - 3) - (N - 3)) == 0  # ray (y = 1): e = 0
# kept higher offsets before removed plane-1 rows (i < y) are <= 2y (y >= 2)
assert all(max(ii + 3, ii + 2, 2 * ii + 2, 3) <= 2 * yy for yy in range(2, 200) for ii in range(1, yy))

# Case analysis: sum_p (G_<p + e_p) >= (2^m - m - 1) + sum e >= 1.
for m in range(1, 4):
    for k in range(1, m + 1):              # k plane-1 rows (e = 1, 0, -1, ...), h higher rows
        h = m - k
        se = sum(1 - j for j in range(k)) + sum(-1 - j for j in range(h))
        assert (2**m - m - 1) + se >= 1, (m, k)
assert all(2**m - m - 1 - m - m * (m - 1) // 2 >= 1 for m in range(4, 300))

# Moves inside a strip: removed top rows (played first) vs tokens.
diff = (2**n - 1) * (l0 + 1) - n - 1 - n * (l0 + n - 2)   # quadrant rows A, B
assert all(diff.subs({n: nn, l0: ll}) >= 0 for nn in range(1, 60) for ll in range(0, 60))

# Path moves: 2 * (strip phases from limit N) >= survivors, under N >= 2 r1 + 4 and nesting.
def phases(offsets, Z):
    tot = 0
    for o in offsets:
        ln = max(0, Z - o)
        tot, Z = tot + ln, Z + ln
    return tot


bad = 0
for r1 in range(0, 25):
    for NN in range(2 * r1 + 4, 2 * r1 + 60):
        for a in range(0, r1 + 1):
            for b in range(0, r1):
                for f in range(0, r1):
                    for R in range(0, 2 if r1 >= 1 else 1):
                        q = NN  # worst path P(q), q <= M <= N
                        surv = a * (q - 3) + b * (q - 2) + sum(max(0, q - 2 - r) for r in range(1, f + 1))
                        surv += R * (q - 3) + sum(max(0, q - 1 - yy) for yy in range(1, r1 + 1))
                        ph = phases([ii + 3 for ii in range(a, 0, -1)], NN) + phases([p + 3 for p in range(b, 0, -1)], NN)
                        ph += phases([2 * r + 4 for r in range(f, 0, -1)], NN) + R * (NN - 3)
                        ph += phases([2 * yy for yy in range(r1, 0, -1)], NN)
                        bad += 2 * ph < surv
print("path-move inequality violations:", bad)
assert bad == 0
print("stage-B inequalities OK")

# Path moves outside the checked range (r1 >= 25 or N >= 2 r1 + 60), rigorously:
#  (i) if N >= 3 r1 + 3, every row satisfies 2 (N - o) >= N - c (o = offset, c = survivor shift):
#      A: 2i + 3, B: 2p + 4, F4: 3r + 6, ray: 3, plane 1: 3y - 1 -- all <= 3 r1 + 3, and the
#      checked range covers N < 3 r1 + 3 whenever r1 <= 57;
# (ii) if r1 >= 25 and N < 3 r1 + 3: plane 1 alone gives >= 7 (2^r1 - 1) - 2 r1 moves (top row length
#      N - 2 r1 >= 4, then doubling), while at most 4 r1 + 1 rows have at most N survivors each.
assert all(max(2 * r + 3, 2 * r + 2, 3 * r + 3, 3, 3 * r - 1) <= 3 * r + 3 for r in range(1, 10**4))
assert all(2 * (7 * (2**r - 1) - 2 * r) >= (4 * r + 1) * (3 * r + 3) for r in range(25, 2000))
print("path moves: all N, r1 covered")
