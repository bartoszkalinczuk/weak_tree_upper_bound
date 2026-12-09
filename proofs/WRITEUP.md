# The weak tree function at 3: tree(3) >= 3*2^48 - 8, and (almost) equality

tree(n) is the length of the longest sequence of rooted unlabeled trees T_1, T_2, ... with
|T_k| <= k + n and no T_i inf-embeddable into a later T_j. Giroux (arXiv 2601.19658) showed
tree(3) >= 3*2^48 - 8 = 844,424,930,131,960; Googology Wiki states 3*2^49 - 2.

## Results
1. **Plane theorem** (exact, every b). Points (x, y), x >= y >= 1, product order, size x + y; the
   i-th move may have size b + i. The longest bad sequence has length
   lambda(2k) = 6*2^(k-1) - 2k - 3, lambda(2k+1) = 2^(k+2) - 2k - 4. (Proves Giroux's Lemma 9.)
2. **Giroux's opening is optimal for itself.** After (()()()) ((()())()), the longest sequence has
   exactly 3*2^48 - 8 trees.
3. **Other openings.** All 97 non-dominated three-tree openings give at most 3*2^48 - 8 (the last one
   at most 2.9*10^12, see section 5). At least two openings reach 3*2^48 - 8. (Correction: two of
   them, (()()()) (((())())) (((()()))()) and (()()()) (((())())) ((()())(())), had an invalid
   earlier bound; they are now settled by the paths-last argument of section 4.)
4. Consequently 3*2^49 - 2 is not reached.

Status: tree(3) = 3*2^48 - 8, with the computer-checked parts listed in section 6 (the last
opening's stage-B argument is in proofs/last_stageB.md).

## 1. Structure after an opening
After T1 = (()()()) (degree <= 2) and T2 = ((()())()) no branch vertex lies below another, so the
remaining trees are the paths P(a) and V(s;x,y) (stem s, legs x >= y). V <= V' coordinatewise,
P(a) <= V(s;x,y) iff a <= s + x. For other openings, the remaining trees are grouped by skeleton
(unary chains contracted); membership depends only on chain lengths capped at 7, and the absence of
homeomorphically reduced trees near the size limit shows that the families seen up to size 24 are
all of them. Each family is a triangle (plane-like), a quadrant {(a, b)}, a ray or finitely many
trees (`treesearch/families.py`, `proofs/check_components.py`).

## 2. Plane theorem (proofs/plane_game.md)
Lower bound: row elimination. Upper bound: a relaxed position "strip of r full rows + c free tokens"
has potential c + G(r, M + c), G(r, N) = (2^r - 1)(N - 2r + 3) - 2r; every move satisfies the
Bellman inequality, which reduces to (2^n - 1 - n) d + h(n) >= 0; the first move from the full
plane reduces to 2 h2(e) - h2(e+2) = (e^2 - e + 2)/2 > 0. A full plane equals a strip of its
playable height: lambda(L) = G(floor(L/2), L).

## 3. Giroux's opening (proofs/multiplane.md, rays.md, quadrant.md)
Third tree V(4;1,1) leaves planes 1..3; potential = plane-ordered strategy (planes 3, 2, 1, then
paths). Removing the destroyed rows gives the exact identity
Final_pre - Final_post = 2^A (sum_p g_p - 1 - K); with g_p >= G_<p + (N - o_p) the cases of 1, 2, 3
destroyed rows are checked directly and >= 4 rows follow from 2^m >= 2 + 2m + m(m-1)/2; moves in a
full plane use lambda(w+2) >= 2 lambda(w) + 1 (N >= 13) plus an exhaustive check (N <= 12).
The other 18 third trees: rays with "killer" tokens (rays.md), the quadrant {V(s;x,1)} with a
schedule potential (quadrant.md: max over interleavings; a move that removes the top of some chains
with total length >= 1 + tokens satisfies Bellman by playing those steps first), or exhaustive GPU
search. Their bounds are at most 1.3*10^10.

## 4. Other openings (proofs/gap2.md)
* First tree not (()()()): 57 openings, exhaustive GPU search, totals at most 184.
* 24 openings: families treated as independent; the schedule potential is bounded by letting each
  family's steps run in ascending offset order (`treesearch/bagbound.py`); largest bound 1.8*10^14.
* (()()()) (((())())) (((()()))()) and (()()()) (((())())) ((()())(())) (correction): the earlier
  generic bound (about 970) was invalid, since `treesearch.families` misclassified the full plane
  V(1;x,y), which stays allowed, as 237 free trees (cap 30) or fixed-height rays (cap 14). With the
  plane as an independent triangle the generic potential is too large, because it lets the paths double
  the limit first. Proof (Lean, `PathKill.lean`, `PathSkel.lean`): every non-path tree at a point with
  first coordinate a contains the path with a + 1 vertices, so a path move turns every other family
  into finitely many trees; the potential with the paths phase applied last, 2 V - M, pays for this
  (each family's survivors are at most twice its gain). Bounds 1.7*10^8 and 3.9*10^7.
* (()()()) (((()()))) ((()())(())): the remaining families map size-preservingly onto Giroux's three
  planes with at least Giroux's comparabilities; only the path inequality changes. Bound 3*2^48 - 8.
* (()()()) (((()()))) (((())())())): planes 1, 2 plus a ray and one free tree, exact ray potential
  R = 2N - 4 with killers V(1;1,1), V(1;2,1), V(2;1,1). Bound 3*2^48 - 8, attained by an explicit
  line (`proofs/check_tie_line.py`).
* (()()()) (((()()))) ((((()))()))): plane 1 + a 3-row strip of rays; bound 1.4*10^14.
* (()()()) ((())(())) T3 (3 openings): quadrants C (offset 3) and Y (offset 1); Y's first move cuts C;
  bound 8.1*10^11.

## 5. The last opening (proofs/last_*.py, gap2.md)
(()()()) (((()()))) (((())(())))): plane 1, a quadrant F3 (offset 3), a triangle F4 (offset 5), the
ray V(2;x,1), paths; plane 1 kills F3, F4 and the ray, F3 and the ray kill F4, V(2;1,1) kills F3.
Best known: F4, F3, plane 1, ~5*10^5. A bound must locate F3's entry limit within 1 of the truth
(entry 9 gives ~3*10^10, entry 10 already exceeds 3*2^48), so dropping kills or cutting only at
first moves is too generous. It needs a Theorem-A-style potential in which plane-1 rows cut F3 row by
row (F3 behaves like two plane-2 triangles above plane 1) and the ray's kills of F3 are kept.

## 6. What the computer checked
`bash proofs/run_all.sh` re-runs everything (~20 min): symbolic identities (sympy), brute-force scans
of every relaxed move type over small positions, finite enumerations, and the exhaustive searches.

**No result depends on the GPU code being correct.** Every GPU computation used in a proof is either
re-derived or certified by independent code (own tree parser and generator in
`proofs/certcheck.py`, own embedding test and certificate checker in `proofs/cert/certcheck.c`,
sharing nothing with `treesearch/`):
* exhaustive searches -> certificates (alive sets per level) checked by the C checker: every
  reachable alive set lies inside a listed one, and no move is legal at the last level
  (`proofs/certify.py`): the 5 side third trees after Giroux's opening (totals 20, 60, 184, 236,
  124), all 57 openings with first tree other than (()()()) (largest total 184), and the 58-tree
  stage A of the last opening;
* embedding matrices and tree lists behind every structure claim (98 instances, 11,397 trees) and
  the coverage of all 511 three-tree openings by the 97 listed ones (`proofs/crosscheck_structure.py`);
* the explicit tie line (`proofs/check_tie_line.py`).
The cross-check found one GPU bug: the embedding kernel read past the end of its arrays for padding
bits of the last size level. It could only crash or set bits outside the universe, so no earlier
result was affected; it is fixed.

Trusted base: Python 3 and its integers, numpy, sympy, gcc, and the checker code (~250 lines of
Python + ~200 lines of C), plus the analytic arguments in proofs/*.md.

**Lean formalisation of the checker** (`lean/`, Lean 4 v4.36.0, no Mathlib; `source lean/env.sh`,
`cd lean && lake build`). `TreeCert/Tree.lean` defines rooted trees and inf-embedding `Emb` (the
recursive characterisation). `Cert.check` (`TreeCert/Check.lean`) re-implements the certificate check;
the embedding table it uses only ever *claims* embeddings that it has verified (matchings are found
by an unverified search and then checked, `Univ.buildD_sound`). Main theorem `Cert.sound`: if
`Cert.check u c = true`, every bad sequence of universe trees from the starting set with
`|T_i| <= start + i + 1 + nlim` has at most `L` trees. Axioms: propext, Classical.choice,
Quot.sound only. The compiled `certcheck` executable (unverified byte parser + verified check) runs
on the same certificate files as the C checker (`TREECERT_LEAN=1 proofs/certify.py ...`).
Not yet formalised: that the universe contains every tree avoiding the opening trees up to `cap`
(the generator's completeness), and the link from these certificates to tree(3) itself.

**Lean proof of the upper bound** (complete). `TreeCert/Assembly.lean` proves `tree3_upper`: every
`Bad 3` sequence has at most 3*2^48 - 8 trees. `opening_reduction` (`Openings.lean`) reduces to the 97
non-dominated openings; `opening_bound` covers all of them (`all_covered`), with no `sorry`.
`#print axioms tree3_upper` lists propext, Classical.choice, Quot.sound and the axioms generated by
`native_decide`, so finite checks (skeleton coverage, start values of potentials, the stage-A levels of
#20) trust the Lean compiler as well as the kernel. The lower bound is proved independently and is not
part of the Lean development. Arguments by opening (index into `openings97`):
* 57 openings whose first tree is not (()()()): `Brooms`, `Height2`, `Spider`, `Pyramid`/`Pyr3`.
* 24 generic (()()()) openings: the skeleton theorem `skel_bound` (`Skel`, `SkelCheck`, `SkelModel`).
* #9, #10, #28, #30: paths last (`PathKill`, `PathSkel`).
* #13 (main line, start value exactly the bound), #12, #17: the plane-ordered potential (`MainLine`,
  `PlaneGame`, `Op12`, `Op17`).
* #15 (the tie, start value exactly the bound): killer tokens counted after the ray (`Op15`).
* #19: plane 1 below a 3-row strip (`Op19`).
* #11: best interleaving of plane-1 rows with the quadrant's chains (`SchedQ`, `Op11`).
* #0, #1, #3: two quadrants, the first move of Y cutting C (`SchedYC`, `GameYC`, `OpYC`).
* #20: stage B (after plane 1's first move) by the potential of `last_stageB.md` (`Sched4`, `Op20Arith`,
  `Op20B`); stage A by a checked search over alive profiles (`Op20A`, `Op20Check`, `Op20Sound`, `Op20`).
  Profiles are merged only when their F3 part and the ray agree exactly: the search then has 60 levels,
  the last empty (stage A has at most 58 trees), with at most ~3300 profiles per level. The coarser merge
  of `last_profiles.py` never runs out of moves. A cold build spends ~8.5 minutes in `checks20_ok`.
