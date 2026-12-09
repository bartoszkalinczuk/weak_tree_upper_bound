"""Upper bound for the relaxed game in which every family is an independent component.

Components: triangle (offset o: rows y have phase Z -> 2Z - (2y + o - 1), H = floor((Z - o)/2) rows,
fixed when the triangle is entered), quadrant (offset o: an open step +1, then phases with offsets
o+1, ..., o+R', R' = Z - o - 2 at opening), ray (one phase Z -> 2Z - o), tokens (+1 each), paths
(final doubling). Any schedule of the free-merge potential uses, for each component, a sub-multiset
of these phases and applies phases Z -> Z + max(0, Z - o); ascending offsets is the best order, and a
component's phase multiset only grows with its entry limit. So for each entry order of the
triangles/quadrants, applying all phases collected so far in ascending order bounds the limit at the
next entry, and the final ascending application bounds the final limit.
"""
import itertools

CAP = 10**18


def apply_sorted(Z, offsets):
    for o in sorted(offsets):
        Z += max(0, Z - o)
        if Z > CAP:
            return CAP
    return Z


def bag_bound(comps, N):
    """comps: list of (kind, value); returns an upper bound on the final limit (before paths)."""
    tok = sum(v for k, v in comps if k == "tok")
    base = [v for k, v in comps if k == "ray"]
    full = [(k, v) for k, v in comps if k in ("tri", "quad")]
    best = 0
    for order in itertools.permutations(full):
        phases, opens = list(base), 0
        Z = apply_sorted(N + tok, phases)
        for k, o in order:
            if Z >= CAP or len(phases) > 200000:
                return CAP
            if k == "tri":
                phases += [2 * y + o - 1 for y in range(1, (Z - o) // 2 + 1)]
            else:
                opens += 1
                phases += list(range(o + 1, o + max(0, Z - o - 2) + 1))
            Z = apply_sorted(N + tok + opens, phases)
        best = max(best, Z)
    return best
