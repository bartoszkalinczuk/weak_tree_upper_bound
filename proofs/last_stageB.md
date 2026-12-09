# Stage B of the last opening: the Bellman inequality

Setting and potential: see `proofs/last_stageB.py`. Relaxed position: higher strips A (F3 rows
y = 1..a, offset i + 3), B (F3 columns p = 1..b, index i = p + 1, offset i + 2), F4 rows r = 1..f
(index i = r + 1, offset 2i + 2), the ray R (index 1, offset 3), plane-1 strip r1 (offset 2y), c
tokens, paths flag. Phi = c + (2F if paths) - (M + c); F = best interleaving of the higher strips
(each top-down), then plane-1 rows, starting from N = M + c. Reachable positions satisfy
a <= r1, b + 1 <= r1, f + 1 <= r1, R <= r1 and N >= 2 r1 + 4 (created as (y0-1, y0-2, y0-2, [y0>=2],
y0-1) at N >= x0 + y0 + 2, preserved by every move), so every strip row has length >= 1.
Covering: a real move removes at least what the relaxed move removes (plane 1 kills F3 / F4 / ray
trees of the cut rows and more; a strip move also kills trees of other strips, which the model keeps).

Move types (inequalities checked by `proofs/check_last_stageB.py`):
1. Token: equality.
2. Move inside a strip (A, B, F4 or R). Merge lemma: play the removed top rows of that strip first,
   then the post-move schedule; it suffices that their total length is >= 1 + tokens. A, B: quadrant
   rows, (2^n - 1)(l0 + 1) - n >= 1 + n(l0 + n - 2); F4: the plane theorem's Q >= 1 + K (plane with
   offset 5); R: N - 3 >= 1 + (x - 1).
3. Plane-1 move (x, y). Pre schedule: removed higher rows (indices >= y), then the post schedule's
   higher part, then the removed plane-1 rows, then the kept ones. The removal identity of Theorem A
   gives Final_pre - Final_post = 2^A (sum_p g_p - 1 - K), with g_p >= G_<p + (N - o_p) because every
   kept higher row before a removed plane-1 row has offset <= 2y <= o_p. With x <= N - 1 - y the
   per-row bounds are e_p = (N - o_p) - tokens_p >= -1 - (i_p - y) for A, B, F4, e = 0 for the ray and
   e = 1 + y - y' for plane-1 rows; hence sum_p (G_<p + e_p) >= (2^m - m - 1) + sum e >= 1 (m <= 3 by
   cases, m >= 4 from 2^m >= 2 + 2m + m(m-1)/2).
4. Path move P(q): everything becomes tokens; it suffices that 2(F - N) covers the survivors, and F - N
   is at least the sum of the strips' phases played one after another. (a) r1 < 25 and N < 2 r1 + 60:
   checked exhaustively. (b) N >= 3 r1 + 3: every single row already satisfies 2(N - o) >= N - c
   (the largest requirement is 3 r1 + 3, from F4 rows and plane-1 rows), and (a) covers N < 3 r1 + 3
   for r1 <= 57. (c) r1 >= 25, N < 3 r1 + 3: plane 1's rows alone give at least 7(2^r1 - 1) - 2 r1
   moves (top row length N - 2 r1 >= 4, doubling), against at most (4 r1 + 1) N survivors; checked
   for 25 <= r1 < 2000 and the left side doubles while the right side is polynomial.
