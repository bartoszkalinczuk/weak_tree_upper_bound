"""Rooted labeled trees: enumeration, canonical ids and a CPU reference inf-embedding check."""
from dataclasses import dataclass, field
from functools import lru_cache

import numpy as np

BRACKETS = ["()", "[]", "{}", "<>"]


@dataclass
class Universe:
    """All rooted trees with labels in range(labels) and at most max_size vertices.

    Trees are numbered so that ids increase with size; a tree is identified by
    (label, sorted tuple of child ids), which makes every id a canonical form.
    """

    max_size: int
    labels: int
    size: list = field(default_factory=list)
    label: list = field(default_factory=list)
    children: list = field(default_factory=list)
    index: dict = field(default_factory=dict)
    level_start: list = field(default_factory=list)

    def __len__(self):
        return len(self.size)

    def count_upto(self, s):
        return self.level_start[min(s, self.max_size) + 1]

    def add(self, lab, kids):
        key = (lab, kids)
        self.index[key] = len(self.size)
        self.size.append(1 + sum(self.size[k] for k in kids))
        self.label.append(lab)
        self.children.append(kids)

    def to_str(self, t):
        o, c = BRACKETS[self.label[t]]
        return o + "".join(self.to_str(k) for k in self.children[t]) + c

    def canon(self, t):
        """Id-independent canonical string (children sorted as strings)."""
        o, c = BRACKETS[self.label[t]]
        return o + "".join(sorted(self.canon(k) for k in self.children[t])) + c

    def to_nested(self, t):
        return (self.label[t], tuple(self.to_nested(k) for k in self.children[t]))

    def parse(self, s):
        """Parse a bracket string such as '([()]{})' into a tree id."""
        pos = 0

        def node():
            nonlocal pos
            lab = next(i for i, b in enumerate(BRACKETS) if b[0] == s[pos])
            pos += 1
            kids = []
            while s[pos] != BRACKETS[lab][1]:
                kids.append(node())
            pos += 1
            return self.index[(lab, tuple(sorted(kids)))]

        t = node()
        assert pos == len(s), s
        return t

    def csr(self):
        off = np.zeros(len(self) + 1, dtype=np.int32)
        off[1:] = np.cumsum([len(c) for c in self.children])
        flat = np.fromiter((k for c in self.children for k in c), dtype=np.int32, count=int(off[-1]))
        return (np.asarray(self.size, dtype=np.int32), np.asarray(self.label, dtype=np.int32), off, flat)


def enumerate_trees(max_size, labels=1):
    u = Universe(max_size, labels)
    u.level_start = [0, 0]

    def multisets(remaining, min_id, hi):
        """Non-decreasing tuples of tree ids (< hi, >= min_id) whose sizes sum to remaining."""
        if remaining == 0:
            yield ()
            return
        for t in range(min_id, hi):
            st = u.size[t]
            if st > remaining:
                break
            for rest in multisets(remaining - st, t, hi):
                yield (t,) + rest

    for s in range(1, max_size + 1):
        hi = len(u)
        for kids in multisets(s - 1, 0, hi):
            for lab in range(labels):
                u.add(lab, kids)
        u.level_start.append(len(u))
    return u


def _match(adj, nleft):
    """Kuhn's algorithm: is there a matching saturating all left vertices? adj[i] = set of right vertices."""
    match_r = {}

    def try_left(i, seen):
        for j in adj[i]:
            if j not in seen:
                seen.add(j)
                if j not in match_r or try_left(match_r[j], seen):
                    match_r[j] = i
                    return True
        return False

    return all(try_left(i, set()) for i in range(nleft))


@lru_cache(maxsize=None)
def embeds(a, b):
    """Reference check: does nested tree a=(label, children) inf-embed (label-preserving) into b?"""
    if any(embeds(a, cb) for cb in b[1]):
        return True
    if a[0] != b[0] or len(a[1]) > len(b[1]):
        return False
    adj = [[j for j, cb in enumerate(b[1]) if embeds(ca, cb)] for ca in a[1]]
    return _match(adj, len(a[1]))


def is_bad_sequence(seq, n=None):
    """Check a list of nested trees is bad; if n is given also check |T_k| <= k + n (else |T_k| <= k)."""
    def sz(t):
        return 1 + sum(sz(c) for c in t[1])

    off = 0 if n is None else n
    if any(sz(t) > k + 1 + off for k, t in enumerate(seq)):
        return False
    return not any(embeds(seq[i], seq[j]) for j in range(len(seq)) for i in range(j))


def enumerate_downset(max_size, labels, forbidden=()):
    """All trees with <= max_size vertices into which no tree of `forbidden` (nested tuples) embeds.

    The set is downward closed and deleting a leaf gives a smaller tree, so every allowed tree
    of size s arises by adding one leaf to an allowed tree of size s-1. ext[t] records the ids
    of allowed one-leaf extensions of t, so each level is built from the previous one.
    """
    subs, sub_index = [], {}

    def collect(t):
        if t not in sub_index:
            kids = tuple(sorted(collect(c) for c in t[1]))
            sub_index[t] = len(subs)
            subs.append((t[0], kids))
        return sub_index[t]

    roots = 0
    for f in forbidden:
        roots |= 1 << collect(f)

    u = Universe(max_size, labels)
    u.level_start = [0, 0]
    masks, ext = [], []

    def mask_of(lab, kids):
        m = 0
        for c in kids:
            m |= masks[c]
        for i, (fl, fk) in enumerate(subs):
            if m >> i & 1 or fl != lab or len(fk) > len(kids):
                continue
            if _match([[j for j, c in enumerate(kids) if masks[c] >> x & 1] for x in fk], len(fk)):
                m |= 1 << i
        return m

    def try_add(key):
        t = u.index.get(key)
        if t is None and key not in rejected:
            m = mask_of(*key)
            if m & roots:
                rejected.add(key)
            else:
                t = len(u)
                u.add(*key)
                masks.append(m)
                ext.append(set())
        return t

    rejected = set()
    for lab in range(labels):
        try_add((lab, ()))
    u.level_start.append(len(u))
    for s in range(2, max_size + 1):
        lo, hi = u.level_start[s - 1], u.level_start[s]
        leaves = range(u.level_start[1], u.level_start[2])
        for t in range(lo, hi):
            lab, kids = u.label[t], u.children[t]
            cands = [tuple(sorted(kids + (l,))) for l in leaves]
            for i, c in enumerate(kids):
                if i and kids[i - 1] == c:
                    continue
                for c2 in ext[c]:
                    cands.append(tuple(sorted(kids[:i] + (c2,) + kids[i + 1 :])))
            for kk in cands:
                r = try_add((lab, kk))
                if r is not None:
                    ext[t].add(r)
        u.level_start.append(len(u))
    return u


def universe_from_trees(trees, labels=1):
    """Smallest subtree-closed Universe containing the given nested trees; returns (u, ids)."""
    seen = {}

    def collect(t):
        if t not in seen:
            for c in t[1]:
                collect(c)
            seen[t] = 1 + sum(seen[c] for c in t[1])
        return t

    for t in trees:
        collect(t)
    order = sorted(seen, key=lambda t: seen[t])
    u = Universe(max(seen.values()), labels)
    ids = {}
    for t in order:
        ids[t] = len(u)
        u.add(t[0], tuple(sorted(ids[c] for c in t[1])))
    u.level_start = [0] + [sum(1 for t in order if seen[t] <= s) for s in range(u.max_size + 1)]
    return u, [ids[t] for t in trees]
