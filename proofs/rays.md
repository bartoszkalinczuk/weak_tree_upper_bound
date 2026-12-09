# Third trees V(3;2,1) and V(2;3,1): planes plus rays

Checks: `PYTHONPATH=. .venv/bin/python proofs/rays.py` (bounds + brute-force Bellman scans) and
`proofs/check_rays.py` (the inequalities used below).

Both proofs reuse the plane inequality of Theorem A (multiplane.md) as a black box:
(PB) for any limit Z, any move (x, y) in plane s with y <= x <= Z - s - y,
     Final(rs, Z) >= Final(rs', Z + 1 + K(rs, x, y)),
where rs' are the cut strips and K the tokens it creates; Final is increasing in Z, and K is
increasing in x. A ray is a chain V(s; x0, y0), s >= s0; its moves never kill trees of other
components.

## T3 = V(3;2,1)
Remaining: planes 1, 2 full, the ray V(s;1,1) (s >= 3, sizes >= 5) and the paths. The ray is
killed only by V(1;1,1), V(2;1,1) ("killers") and by paths.
Relaxed position: (rs, paths, ray alive?, c ordinary tokens, ck killer tokens, M). Potential
  ray alive: Phi = c + ck + Final(rs, paths, R + ck) - (M + c + ck),  R = 2(M + c) - 3,
  ray gone:  the Theorem A potential with c + ck tokens.
* ordinary token: equality. Killer token (kills the ray): needs R >= M + c.
* ray move at size z <= M: the z - 5 smaller ray trees become tokens; needs
  M + c + z - 4 <= 2(M + c) - 3.
* killer move V(t;1,1): ray gone; (PB) at Z = M + c + ck, then monotonicity.
* other plane move (x, y): (PB) at Z0 = R + ck with x' = Z0 - s - y. Per destroyed row,
  tokens(Z0) - 2 * actual tokens >= s + y + y' - 3 >= 0, and row y of plane s gives
  s + 2y - 3 plus 1 for its killer token if y = 1; so 1 + K(Z0) >= 2 + 2 K_ordinary + K_killer,
  which is exactly the post-move potential's start.
* path move P(a): everything left becomes tokens; needs 3N - 6 + 2P >= 2N - 4 + tok, true by
  2P >= tok (path lemma of Theorem A) and N >= 2.
Initial position (full, full, -), paths, ray alive, c = ck = 0, M = 7 gives
total <= 3 + Phi = 12,884,901,880.

## T3 = V(2;3,1)
Remaining: plane 1 full, the rays V(s;1,1), V(s;2,1), V(s;2,2) (s >= 2, sizes >= 4), paths.
Rays are treated as independent (dropping the kills between them and by plane 1 only enlarges
the relaxed game). Potential with k live rays: Phi = c + Final(rs, paths, R_k) - (M + c),
R_k = 2^k (M + c - 2) + 2.
* token: equality. Ray move at size z: at most z - 4 tokens, R_(k-1)(N + z - 3) <= R_k(N).
* plane move: (PB) at Z = R_k(N); per row tokens(Z) - 2^k * actual >= (2^k - 1)(s + y + y' - 2)
  >= 2^k - 1, hence 1 + K(Z) >= 2^k (1 + K_actual).
* path move: rays become at most a - 3 tokens each; needs
  2^(k+1)(N - 2) + 4 + 2P >= 2N + tok + k(N - 3), true for N >= 3.
Initial position gives total <= 3 + Phi = 8,388,600.
