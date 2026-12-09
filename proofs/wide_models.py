"""Parameter models for the 57 openings whose first tree is not (()()()).

First trees and what they leave (each tree written by its root's children):
  ((()()))  forbids a branch vertex below the root: every tree is a *spider* (paths hanging from the
            root); a spider is the multiset of its leg lengths.
  (((())))  forbids 4-vertex paths: every tree has height <= 2, i.e. is the multiset of the numbers of
            leaves of the root's children.
  ((())())  forbids a branch vertex with a non-leaf child: every tree is a path or a *broom*: a stem
            of s vertices whose last one has k >= 2 leaf children.
Coordinates (all of them "cumulative", so that the embedding order is implied by the coordinatewise
order and the size is a constant plus the sum of the coordinates):
  spider: c_j = number of legs of length >= j (j = 1, 2, ...); size = 1 + sum c_j
  height 2: d_j = number of root children with >= j leaves (j = 0, 1, ...); size = 1 + sum d_j
  broom: (s, k); size = s + k; paths: (a,); size = a
`coords` returns (family label, coordinate tuple); trees with long legs / many leaves just get
longer tuples, so a label also records the tuple length.
"""


def kids(t):
    return t[1]


def is_path(t):
    while kids(t):
        if len(kids(t)) != 1:
            return False
        t = kids(t)[0]
    return True


def depth(t):
    return 1 + max((depth(c) for c in kids(t)), default=0)


def coords(t, group, B=0):
    """(label, coordinates). Spiders: legs longer than B sorted decreasingly (their number is the
    label), then c_j = number of legs of length >= j for j = 1..B. Height-2 trees: the same with the
    numbers of leaves of the root's children, children with more than B leaves being "long" and
    d_j = number of children with >= j leaves for j = 0..B. Brooms: (s, k); paths: (a,).
    Coordinatewise order implies the embedding (Hall's condition for the injection of legs /
    children); the size is a per-label constant plus the sum of the coordinates."""
    if group == "spider":
        legs = sorted((depth(c) for c in kids(t)), reverse=True)
        assert all(is_path(c) for c in kids(t))
        long = tuple(l for l in legs if l > B)
        c = tuple(sum(1 for l in legs if l >= j) for j in range(1, B + 1))
        return ("spider", len(long)), long + c
    if group == "height2":
        assert depth(t) <= 3
        degs = sorted((len(kids(c)) for c in kids(t)), reverse=True)
        long = tuple(m for m in degs if m > B)
        d = tuple(sum(1 for m in degs if m >= j) for j in range(0, B + 1))
        return ("height2", len(long)), long + d
    if group == "broom":
        if is_path(t):
            return ("path", 1), (depth(t),)
        s, u = 1, t
        while len(kids(u)) == 1:
            u, s = kids(u)[0], s + 1
        assert all(not kids(c) for c in kids(u)) and len(kids(u)) >= 2
        return ("broom", 2), (s, len(kids(u)))
    raise ValueError(group)


def min_size_of_label(group, B, k):
    """Smallest tree with k long legs / children (all other coordinates minimal)."""
    if group == "spider":
        return 1 + k * (B + 1)
    if group == "height2":
        return 1 + k * (B + 2)
    return 0


GROUP = {"((()()))": "spider", "(((())))": "height2", "((())())": "broom"}
SIZE_CONST = {"spider": 1, "height2": 1, "broom": 0, "path": 0}
