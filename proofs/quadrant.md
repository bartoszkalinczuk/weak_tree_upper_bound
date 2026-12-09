# Third trees V(1;3,2) and V(2;2,2): the quadrant family

Checks: `PYTHONPATH=. .venv/bin/python proofs/schedules.py` (bounds + brute-force Bellman scans)
and `proofs/check_quadrant.py` (inequalities).

Remaining trees:
* T3 = V(1;3,2): the quadrant Y = {V(s;x,1)} (s, x >= 1, size s + x + 1), the ray V(s;2,2)
  (s >= 1, sizes >= 5) and the paths.
* T3 = V(2;2,2): plane 1 (full) and Q = {V(s;x,1): s >= 2} (written s -> s-1: offset o = 2),
  and the paths. A plane-1 tree V(1;X,1) kills the Q trees with x >= X; nothing else interacts.

Quadrant positions. Unopened, or (C, Cr, R): the columns s <= C (all x) and the rows x <= R over
s > Cr are alive (Cr >= C), everything else alive in Q is a token. Playing a row tree (s, x) cuts
rows x..R to s' < s (tokens) and sets R = x - 1; playing a column tree (s, x) cuts columns s..C to
x' < x (tokens), kills rows >= x, and sets C = s - 1. The first move (s0, x0) opens
(s0-1, s0-1, x0-1) with no tokens. Invariants: M + c >= R + o + Cr and M + c >= C + o.

## Schedule potential
Phi = c + (2F if paths alive else F) - (M + c), where F = max over schedules of the final limit
starting from N = M + c. A schedule interleaves, in any order compatible with the chains:
plane-1 rows top-down (a full plane takes height floor((Z-1)/2) when first entered), quadrant
rows top-down, quadrant columns top-down, an "open" step (+1, any (s0, x0) with s0 + x0 + o <= Z)
for an unopened quadrant, and the ray (Z -> 2Z - 4). Every step is increasing in Z.

Merge lemma. If a move removes the top parts of some chains (total length L when those removed
steps are played first from N, in chain order), leaves the remaining chains unchanged and creates K
tokens, then L >= 1 + K implies Phi(before) >= 1 + Phi(after): for any schedule s' after the move,
"removed steps, then s'" is a schedule before it, with value s'(N + L) >= s'(N + 1 + K).

Move types:
* token: equality.
* quadrant open: equality (open first with the same choice).
* quadrant row / column move: L = (2^n - 1)(l0 + 1) - n >= 1 + n(l0 + n - 2) >= 1 + K.
* plane-1 move in a row y >= 2: L >= 1 + K by the plane theorem (strip: Q >= 1 + K;
  full: removed virtual rows >= 1 + T(x - y)).
* plane-1 move in row 1 at X: also kills quadrant rows >= X (no tokens) and turns the C columns
  into C(X - 1) tokens; columns played after the plane rows give (2^C - 1)(N - C) - C >= C(N - 3).
  If the quadrant was unopened it becomes (0, 0, X - 1), which is the "open (1, X)" step: legal
  right after the removed steps and worth +1.
* ray move at size z: N - 4 >= 1 + (z - 5).
* path move P(a): everything becomes tokens; it suffices that 2(F - N) covers the tokens, which
  holds component by component (ray 2(N - 4) >= N - 3; quadrant rows/columns at least as long as
  their surviving points; unopened quadrant 2(2^(N-o) - N + o - 1) >= T(N - 1); plane 2P >= tok).

Bounds (exact schedule search): total <= 1,856 for T3 = V(1;3,2) and <= 8,847,366 for
T3 = V(2;2,2), far below 3*2^48 - 8.
