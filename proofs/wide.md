# Openings whose first tree is not (()()()): families and generic bounds

Check: `PYTHONPATH=. .venv/bin/python proofs/check_wide_models.py` (all 57 non-dominated openings;
largest bound 192,538). This replaces the exhaustive-search certificates for these openings.

## Structure (one lemma per first tree)
* T1 = ((()())) = V(2;1,1). A branch vertex with an ancestor would receive T1 (root to the ancestor,
  cherry to the branch vertex). So every allowed tree branches only at its root: a *spider*,
  determined by the multiset of its leg lengths (a path is a spider with one leg).
* T1 = (((()))) = P(4). No root-leaf path has 4 vertices: height <= 2, so the tree is the multiset of
  the numbers of leaves of the root's children.
* T1 = ((())()) = V(1;2,1). A vertex with two children one of which is not a leaf would receive T1;
  so every branch vertex has only leaf children and there is at most one branch vertex: the tree is
  a path or a *broom* B(s, k) (stem of s vertices, k >= 2 leaves at its end).

## Coordinates and order
Spiders: legs longer than a threshold B listed in decreasing order (their number is the label),
then c_j = #legs of length >= j for j = 1..B. Height-2 trees: likewise with the numbers m of leaves
of the root's children (long if m > B) and d_j = #children with >= j leaves, j = 0..B. Brooms: (s, k).
* Coordinatewise <= implies embedding: the root goes to the root and the legs / children are matched
  injectively; Hall's condition for that matching is exactly "for every j, at least as many legs /
  children of size >= j", i.e. the cumulative coordinates (and for the sorted long legs, the
  i-th longest of one is at most the i-th longest of the other). Brooms: stem to stem, leaves to leaves.
* Size = constant (per label) + sum of coordinates: 1 + sum_j c_j for spiders (each leg of length l
  is counted once for each j <= l), 1 + sum_j d_j for height-2 trees, s + k for brooms.

## Finitely many families
* Labels form an initial segment 0..K: removing a long leg / child keeps a tree allowed (it embeds
  into the original). The smallest tree with K + 1 long ones has 1 + (K+1)(B+1) (spiders) or
  1 + (K+1)(B+2) (height 2) vertices; it is checked to be absent below the size bound N = 26, so
  it is forbidden, hence every tree with K + 1 or more long ones is forbidden.
* Within a label, membership depends only on the coordinates capped at 7: the opening trees have at
  most 6 vertices, and an embedding of such a tree uses at most 6 legs / children, each only up to
  length / leaf number 6, so shrinking larger coordinates to 7 neither creates nor destroys
  embeddings of the opening trees. Hence coordinates that reach 7 are unbounded, the others take
  the finitely many values seen below N, and each slice (bounded coordinates fixed) is a triangle,
  a quadrant, a ray or a finite set.

## Bound
Each slice becomes a family of the generic relaxed game (shifted so that its coordinates start at
1, sizes unchanged; extra model points only enlarge the game); kills between families are dropped;
paths are a ray. treesearch/bagbound.py bounds that game (merge lemma, quadrant.md; per-family
inequalities: plane theorem, quadrant rows / columns, rays).
