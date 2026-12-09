# Gap 2: openings other than Giroux's

The non-dominated 3-tree openings (exhaustive, `hybrid.openings(3, 3)`) are 97 states. Every
sequence of length >= 3 passes through one of them or through a state they dominate.

| group | count | status | how |
|---|---|---|---|
| Giroux T1, T2 = (()()()) ((()())()) | 7 | <= 3*2^48 - 8 | multiplane.md, rays.md, quadrant.md |
| first tree not (()()()) | 57 | exact totals, largest 184; analytic bounds, largest 192,538 | `proofs/gap2_exact.py` (exhaustive, certified) and `proofs/wide.md` + `check_wide_models.py` (no search) |
| (()()()) + T2 != ((()())()), generic | 24 | bounds, largest 1.8e14 | `proofs/check_components.py`, `proofs/gap2_bags.py` |
| (()()()) (((())())) T3, T3 in {(((()()))()), ((()())(()))} | 2 | <= 1.7e8, <= 3.9e7 (earlier bound invalid, see below) | Lean `PathKill.lean`, `PathSkel.lean` (paths last) |
| (()()()) (((()()))) ((()())(())) | 1 | <= 3*2^48 - 8 | `proofs/check_opening_tri.py` (Giroux's planes, modified path lemma) |
| (()()()) (((()()))) (((())())()) | 1 | <= 3*2^48 - 8 (tie) | `proofs/check_two_openings.py` (planes 1, 2 + ray, R = 2N - 4) |
| (()()()) (((()()))) ((((()))())) | 1 | <= 1.4e14 | `proofs/check_two_openings.py` (plane 1 + 3-row strip) |
| (()()()) ((())(())) T3, T3 in {(((())())()), (((()()))()), (((()())()))} | 3 | <= 8.2e11 | `proofs/check_atop.py` (Y's first move cuts C) |
| (()()()) (((()()))) (((())(()))) | 1 | <= 2.9e12 | `proofs/last_*.py` (split at plane 1's first move) |

**Correction (Lean formalisation).** For (()()()) (((())())) (((()()))()) and (()()()) (((())()))
((()())(())), the whole plane V(1;x,y) stays allowed (independent C check up to x = 12), but
`treesearch.families.component_members` classified it as 237 free trees at size cap 30 (and as rays
of fixed height at cap 14), so the generic bound of about 970 reported for them was wrong. With the
plane as an independent triangle the generic potential is 1.3*10^16 resp. 7.5*10^14 (Lean exploration
`lean/SkelMain.lean`), too large or without margin, because the relaxation lets the paths be played
before the plane, while a path P(a) kills all plane trees with x + 1 >= a. Settled in Lean with the
paths played last: every non-path tree at first coordinate a contains the path with a + 1 vertices, so
a path move leaves only finitely many trees, and the potential 2 V - M (V = generic potential without
the paths) pays for them; bounds 171,966,549 and 38,797,389.

Generic method (24 openings). Remaining trees are split into families by skeleton (unary chains
contracted); membership depends only on chain lengths capped at 7, and there are no reduced trees
near the size limit, so the families found up to size 24 are all of them. Each family is a
triangle, quadrant, ray or finitely many tokens; the model order implies the real embedding (GPU
check). Dropping all kills between families gives a relaxed game whose schedule potential obeys the
Bellman inequality (merge lemma of quadrant.md, per-family inequalities). `treesearch/bagbound.py`
bounds that potential by letting each family's phases (fixed when it is entered) run in ascending
order; paths are a ray with offset 0.

Open: (()()()) (((()()))) (((())(()))). Remaining families: plane 1 V(1;x,y) (triangle, offset 1),
F3 = root with a leg y and a child branching into (p, 1) (quadrant, offset 3), F4 = root with two
children branching into (p, 1) and (r, 1) (triangle, offset 5), the ray V(2;x,1) and the paths.
Kills: plane 1 kills F3, F4 and the ray; F3 and the ray kill F4; the ray's V(2;1,1) kills all of F3.
Best known play F4 -> F3 -> plane 1 gives about 5*10^5. Dropping kills (or cutting only at first
moves) lets plane 1 or F3 be played after much larger families and the bound explodes; it needs a
Theorem-A-style potential in which plane-1 rows progressively cut F3 (F3 behaves like two copies of
a plane-2 triangle sitting above plane 1).

### Progress on the last opening (proofs/last_*.py)
* `last_opening.py`: exact parameter model (paths, V(1;x,y), F3, F4, ray), equal to the real
  embedding order on all 319 remaining trees up to size 20.
* `last_stageB.py`: bound after plane 1's first move (higher strips A/B/F4/ray cut row by row by
  plane-1 moves, then plane-1 rows, then paths); brute-force Bellman scan: 78,312 moves, 0 violations
  on reachable positions (invariants a <= r1, b + 1 <= r1, f + 1 <= r1, R <= r1, N >= 2 r1 + 4).
  Analytic proof sketch: generalized Case A (e_p >= -1 - (i_p - y) for every strip type, kept higher
  offsets <= removed plane-1 offsets), quadrant/plane inequalities inside strips.
* `last_stageA.py`: before plane 1 and paths, the longest F3/F4/ray sequence from limit 7 has 58
  trees (exhaustive GPU), so plane 1 starts at limit <= 65 (a tie would need 95).
* `last_combine.py`: evaluates the stage-B bound at every non-dominated stage-A position; worst
  total so far 1,070,456 (levels 0-7) but the frontier explodes (406,477 positions at level 7).
  Next: summarise positions by their F3/F4/ray profiles (B_y, columns, F4 rows, ray bound), which is
  all the bound depends on, or bound stage A with its own potential instead of enumerating it.

### Closed (bound 2,933,462,663,160)
`last_profiles.py` replaces the exploding enumeration: stage-A positions are tracked by their alive
profiles and merged by key (full F3 rows / columns / F4 rows / ray) into unions, which is sound
(every real position lies in a tracked one, successors of subsets lie in successors of supersets,
and the stage-B bound is monotone in the alive sets). Over all 59 levels (stage A has at most 58
trees) and all first plane-1 moves the total is at most 2,933,462,663,160. Remaining cases are tiny:
a path P(a) before plane 1 (a <= 66) leaves only trees of depth < a, fewer than 10^4; without any
plane-1 move the total is at most 3 + 58 + 66 + 66.
Stage B's Bellman inequality: proofs/last_stageB.md (move by move, inequalities in
check_last_stageB.py), plus the brute-force scan of 78,312 moves.

**Correction (Lean formalisation).** The coarse merge above does not terminate on its own: unions of
positions with the same key keep F3 columns alive, so the tracked levels never become empty, and the
"at most 58 trees" really comes from the exhaustive search of `last_stageA.py`. Merging only positions
whose F3 profile and ray bound agree exactly (F4 rows merged by maximum) terminates: 60 levels, the last
empty, so stage A has at most 58 trees without appeal to the GPU search. The Lean proof (`TreeCert/Op20*.lean`)
uses this merge, checks every level by `native_decide`, and bounds the stage-B potential at every
first plane-1 move (taking the longest admissible leg, whose survivors contain those of any shorter one).
All 97 openings are now proved in Lean (`tree3_upper`, see WRITEUP.md).
