# Gap 1: optimality of plane-ordered play after Giroux's opening

Checks: `PYTHONPATH=. .venv/bin/python proofs/check_multiplane.py` (lemmas, finite cases, value)
and `proofs/side_first_moves.py` (exact GPU values for small alternative third trees).

Setting (Lemma 1 of plane_game.md): after T1 = (()()()), T2 = ((()())()) the usable trees are the
paths P(a) and V(s;x,y) (x >= y >= 1); tree k may have k+3 vertices, so T3 has size <= 6 and
afterwards the limit is M = 7, 8, ...

## Theorem A (main line)
If T3 = V(4;1,1), no continuation is longer than the plane-ordered one; the total is 3*2^48 - 8.

### Relaxed positions and the potential
After V(4;1,1) only planes s = 1,2,3 survive. A relaxed position is (r_1 >= r_2 >= r_3, P, c, M):
r_t is a strip height (rows 1..r_t of plane t are fully alive) or "full"; P says whether all paths
are alive; c counts extra "tokens" (any other alive trees, played without size limit and
without killing anything). It covers a true position if every alive tree is in a strip, is a
path while P holds, or is one of c tokens. Invariant for finite strips: M + c >= t + 2 r_t.

Phi = c + Final(N) - N with N = M + c, where Final is the limit reached by the plane-ordered
strategy: planes 3, 2, 1 in turn, a strip r at limit Z adding G(r, Z - t) moves, a full plane
lam(Z - t) moves, then (if P) all paths, doubling the limit.
G(r, L) = (2^r - 1)(L - 2r + 3) - 2r, and lam(L) = G(floor(L/2), L) (a full plane equals a strip
of its playable height at entry).

Covering is preserved by every true move if moves update the relaxed position as follows: a token
move removes a token; a path move P(a) turns the shorter paths and the strip points with
s + x < a into tokens and empties all strips; a move (x, y) in plane s turns the points of rows
y.. of planes t >= s with first coordinate < x into tokens and cuts those strips to y - 1.
So if Phi(pos) >= 1 + Phi(pos') for every relaxed move, the remaining true length is <= Phi.

### Bellman inequality, by move type
* Token: equality.
* Path move: needs 2 * (plane moves) >= tokens created; per finite strip
  2Q - tokens = (2^(r+1) - 2 - r) d + c(r) with c(r) >= 0; per full plane 2 lam(L) >= T(L - 1).
* V-move, all affected planes are finite strips (Case A). Removing the destroyed rows from the
  plane-ordered strategy gives the exact identity
      Final_pre(N) - Final_post(N + 1 + K) = 2^A (sum_p g_p - 1 - K),
  where p runs over destroyed rows in strategy order, g_p = (row length)/2^(kept rows before p).
  With g_p = G_<p + (N - weighted average of offsets) one gets g_p >= G_<p + (N - o_p) >= G_<p + 1
  (uses S - s <= 2), and g_p - tokens_p >= G_<p + e_p with e_p = 1 + (s - t_p) - (y'_p - y).
  m = 1, 2, 3 destroyed rows: direct case check; m >= 4: 2^m >= 2 + 2m + m(m-1)/2.
* V-move in a full plane s (Case B). With A = N - s - 2y, beta = moves of the higher planes
  and B = their kept rows: plane s alone gives >= 2^(floor(beta/2) - B) (1 + T(A)) using
  lam(A+2) >= 1 + T(A) and lam(w+2) >= 2 lam(w) + 1; every other plane costs at most T(A) tokens.
  For N >= 13 any higher plane with a non-empty strip has P/2 - kappa >= 5/2, so the exponent is
  >= 2 and the inequality holds; N <= 12 is checked exhaustively (2814 moves, exact arithmetic).

The covering after V(4;1,1) is (full, full, full, P, 0, 7), so the total is at most
3 + Final(7) - 7 = 3*2^48 - 8, which the plane-ordered sequence attains.

## The other third trees
| T3 | bound on total length | how |
|---|---|---|
| V(1;1,1) | 10 | only paths remain |
| V(2;1,1) | 40 | Theorem A machinery with 1 plane |
| V(3;1,1) | 760 | Theorem A machinery with 2 planes |
| P(a), a <= 6 | <= 28 | only V with s + x < a remain |
| V(1;2,1) | 20 (exact) | GPU exhaustive |
| V(1;3,1) | 60 (exact) | GPU exhaustive |
| V(2;2,1) | 184 (exact) | GPU exhaustive |
| V(1;4,1) | 236 (exact) | GPU exhaustive |
| V(1;2,2) | 124 (exact) | GPU exhaustive |
| V(3;2,1) | 12,884,901,880 | rays.md (planes + ray with killer tokens) |
| V(2;3,1) | 8,388,600 | rays.md (plane 1 + three independent rays) |
| V(2;2,2) | 8,847,366 | quadrant.md (schedule potential) |
| V(1;3,2) | 1,856 | quadrant.md (schedule potential) |

So every third tree other than V(4;1,1) gives a strictly shorter sequence, and:

**Theorem.** After T1 = (()()()), T2 = ((()())()), the longest sequence has exactly 3*2^48 - 8
trees (third tree V(4;1,1), then plane-ordered play).
