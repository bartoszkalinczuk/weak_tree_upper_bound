"""Check the wide-opening models and bound all 57 openings with the generic bag bound.

For each opening: every remaining tree (up to size N) gets coordinates; trees are grouped by label
and by the values of their bounded coordinates (membership only depends on coordinates capped at 7,
since the forbidden trees have <= 6 vertices); each group is a triangle, quadrant, ray or finite
set of tokens. Checked: sizes are offset + free coordinates, and the coordinatewise order implies
the real embedding (independent matrix, proofs/certcheck.py). Then treesearch.bagbound bounds the
relaxed game (families independent, paths included as a ray)."""
import itertools
from collections import defaultdict

from proofs.certcheck import matrix
from proofs.wide_models import GROUP, coords, min_size_of_label
from treesearch.bagbound import bag_bound
from treesearch.hybrid import _s, openings
from treesearch.trees import enumerate_downset, enumerate_trees

N, CAPC = 26, 7
MAIN = 3 * 2**48 - 8
u0 = enumerate_trees(8)


def nested(s):
    def node(i):
        ks, i = [], i + 1
        while s[i] == "(":
            k, i = node(i)
            ks.append(k)
        return (0, tuple(ks)), i + 1
    return node(0)[0]


def components(F, B):
    names, M = matrix(F, N)
    pos = {s: i for i, s in enumerate(names)}
    group = GROUP[F[0]]
    fam = defaultdict(list)
    for s in names:
        lab, c = coords(nested(s), group, B)
        fam[lab].append((s, s.count("("), c))
    # finitely many labels: they form an initial segment 0..K (dropping a long leg / child keeps a
    # tree allowed), and the smallest tree with K + 1 long ones fits below N, so it is not allowed
    if group in ("spider", "height2"):
        ks = sorted(k for (g, k) in fam if g == group)
        K = ks[-1]
        assert ks == list(range(K + 1)), (F, B, "labels not an initial segment")
        assert min_size_of_label(group, B, K + 1) <= N, (F, B, "label set not shown finite")
    comps = []
    for lab, items in fam.items():
        dim = len(items[0][2])
        unb = [i for i in range(dim) if max(c[i] for _, _, c in items) >= CAPC]
        groups = defaultdict(list)
        for it in items:
            groups[tuple(None if i in unb else it[2][i] for i in range(dim))].append(it)
        for key, its in groups.items():
            fr = [i for i in unb if max(c[i] for _, _, c in its) >= CAPC]
            # Shift coordinates so that the family sits inside the bag model's family (coordinates
            # >= 1; for a triangle one common shift keeps "first >= second"). Real trees then map
            # to model points of the same size; extra model points only enlarge the relaxed game.
            pts = {tuple(c[i] for i in fr) for _, _, c in its}
            if len(fr) == 2:
                i, j = fr
                if all(a >= b for a, b in pts) or all(b >= a for a, b in pts):
                    kind = "tri"
                    if not all(a >= b for a, b in pts):
                        fr = [j, i]
                    lo_small = min(c[fr[1]] for _, _, c in its)
                    shift = [lo_small - 1, lo_small - 1]
                else:
                    kind = "quad"
                    shift = [min(c[i] for _, _, c in its) - 1 for i in fr]
            elif len(fr) == 1:
                kind = "ray"
                shift = [min(c[fr[0]] for _, _, c in its) - 1]
            elif len(fr) == 0:
                kind, shift = "tok", []
            else:
                raise AssertionError(f"{len(fr)}-dimensional family {lab} after {F}")
            off = {sz - sum(c[i] - shift[j] for j, i in enumerate(fr)) for _, sz, c in its}
            assert not fr or len(off) == 1, (lab, key, "size is not offset + coordinates")
            off = min(off)
            if kind == "tri":
                assert all(c[fr[0]] - shift[0] >= c[fr[1]] - shift[1] >= 1 for _, _, c in its)
            # model order implies real embedding inside the family
            for (s1, _, c1), (s2, _, c2) in itertools.product(its, its):
                if all(x <= y for x, y in zip(c1, c2)):
                    assert M[pos[s1], pos[s2]], (F, lab, c1, c2)
            comps.append((kind, len(its) if kind == "tok" else off))
    return comps


if __name__ == "__main__":
    ops, _ = openings(3, 3)
    worst = 0
    for F in ops:
        names = [_s(t) for t in F]
        if names[0] == "(()()())":
            continue
        comps, err = None, None
        for B in range(0, 5):
            try:
                comps = components(names, B)
                break
            except AssertionError as e:
                err = e
        assert comps is not None, (names, err)
        b = bag_bound([("ray", 0) if k == "path" else c for c in comps for k in [c[0]]], 7)
        total = 3 + b - 7
        worst = max(worst, total)
        shown = sorted(c for c in comps if c[0] != "tok")
        ntok = sum(c[1] for c in comps if c[0] == "tok")
        print(f"{' '.join(names)}: B = {B}, generic bound {total:,}  {shown} + {ntok} tokens", flush=True)
    print(f"largest generic bound over the 57 openings: {worst:,} ({'<' if worst < MAIN else '>='} 3*2^48-8)")
