# What is proven about tree(3) after Giroux's opening

Machine checks: `PYTHONPATH=. .venv/bin/python proofs/check_plane_theorem.py`.

## Lemma 1 (structure)
After T1 = (()()()) and T2 = ((()())()), the usable trees are exactly the paths P(a) and the
trees V(s;x,y): a stem of s vertices whose last vertex has two legs (paths) of x >= y >= 1
vertices. Order: V <= V' iff s<=s', x<=x', y<=y'; P(a) <= V(s;x,y) iff a <= s+x; V never <= P.

Proof. Avoiding T1 means every vertex has <= 2 children. If a branch vertex v had a branch
vertex w below it, map T2's root to v, its cherry to w (two children of w), and its leaf into
v's other child subtree: T2 would embed. So no branch vertex lies below another; two
incomparable branch vertices would have a branch vertex as their meet, so there is at most
one branch vertex. An inf-embedding V -> V' must send the meet of the two leaves (the branch
vertex) to the branch vertex, hence the coordinatewise rule; a path embeds iff it fits on the
longest root-leaf path (s+x). Also checked against the GPU embedding matrix up to size 22.

## Lemma 2 (lower bound)
The plane-ordered sequence (planes s = 4,3,2,1; inside a plane rows y from high to low, in a
row x from the largest allowed down to y; then all paths, longest first) is bad and respects
|T_k| <= k+3. Any earlier element differs from a later one by a larger s, or the same s and a
larger y, or the same (s,y) and a larger x, so it is not <=; V never embeds in a path and
paths decrease. Hence tree(3) >= 3*2^48 - 8.

## Theorem 3 (one plane, exact for every b)
Plane game: points (x,y), x >= y >= 1, product order, size x+y; the i-th move (i = 0,1,...)
must have size <= b+i. Its longest bad sequence has length
lambda(2k) = 6*2^(k-1) - 2k - 3 and lambda(2k+1) = 2^(k+2) - 2k - 4.

Lower bound: the row strategy of Lemma 2.

Upper bound. Let Strip(r) = rows 1..r of the plane, and G(r,N) = (2^r - 1)(N - 2r + 3) - 2r.
Say a position (D, M) (alive down-set D, next size limit M) is covered by (r, c) if
D is contained in Strip(r) united with some set C of c points, and N := M + c >= 2r.
Claim: then the remaining length is at most Phi(r,c,M) := c + G(r, M + c).

By induction on the (finite) game tree. If D = C (r = 0) at most c moves remain. Otherwise
take any legal move p:
* p in C: the new position is covered by (r, c-1) at limit M+1, and
  1 + Phi(r, c-1, M+1) = Phi(r, c, M).
* p = (x,y) in Strip(r), y <= r, x+y <= M: the survivors in rows y..r satisfy x' < x, so the
  new position is covered by (y-1, c+K') at limit M+1 with K' = sum_{y'=y..r} (x-y')^+, and
  N' >= M+1 > 2(y-1). Phi is increasing in c and K' is increasing in x, so with x = N - y,
  n = r-y+1, d = N-2r >= 0 we need 1 + K + G(y-1, N+1+K) <= G(r, N) where
  K = n d + 3n(n-1)/2. Since G(r,N) = Q + G(y-1, N+Q) with Q = (2^n - 1)(d+3) - 2n
  (identity (1) in the checker) and G(y-1, .) has slope 2^(y-1) - 1, the inequality is
  equivalent to Q >= 1 + K, i.e. (2^n - 1 - n) d + h(n) >= 0 with
  h(n) = 3*2^n - 4 - 2n - 3n(n-1)/2, h(1) = 0, h(n+1) - h(n) = 3*2^n - 2 - 3n >= 1.
From the full plane, a first move (x,y) leaves a position covered by (y-1, T(x-y)) at limit
b+1 (T = triangular numbers), and b+1 > 2(y-1). With x = b-y and e = x-y the bound is
F(e) = 2^((b-e)/2 - 1) (T(e)+e+6) - b - 3. Because 2 h2(e) - h2(e+2) = (e^2-e+2)/2 > 0 for
h2(e) = T(e)+e+6, F is maximised at e = b mod 2, where it equals lambda(b). QED.

This proves Giroux's Lemma 9 (stated there without a full optimality proof): his
L(x) = 6*2^x - 2x - 6 equals lambda(2x+2) - 1, the plane game minus the symmetric (x+1,x+1)
tree that he counts as the entering step.

## Not proven
1. That playing the planes one after another, highest stem first, is optimal for the whole
   V-game (no interleaving across planes, paths only at the end, and the best first move).
   Checked exactly only for small instances (15 cases, values up to 183).
2. That Giroux's T1, T2 is the best opening: 20 non-dominated two-tree openings and 97
   three-tree openings exist; the others are not analysed beyond small capped searches.
So tree(3) >= 3*2^48 - 8 is a theorem; tree(3) = 3*2^48 - 8 is not.
