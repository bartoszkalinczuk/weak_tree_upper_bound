"""Independent checker for exhaustive-search certificates (no GPU, no shared tree code).

A certificate for "every sequence continuing after the trees F, from index start+1 on with
|T_k| <= k + n and every tree taken from the universe, has at most L more trees" consists of the
universe (canonical bracket strings, sorted by size) and, for each level k = 0..L, a list of alive
sets. This module regenerates the universe on its own (all trees with <= cap vertices avoiding F,
optionally minus paths and V(1;x,y) trees) and hands everything to proofs/cert/certcheck.c, which
computes the embedding order itself and checks that the listed sets cover every reachable alive set.
Soundness: a subset has fewer legal moves and smaller successors, so by induction every reachable
alive set after k moves lies inside a listed level-k set; no move is legal at level L.
"""
import os
import subprocess
import sys
import tempfile

sys.setrecursionlimit(100000)
HERE = os.path.dirname(os.path.abspath(__file__))
EXE = os.path.join(HERE, "cert", "certcheck")
LEAN_EXE = os.path.join(HERE, "..", "lean", ".lake", "build", "bin", "certcheck")


def parse(s):
    """Bracket string -> nested tuple of sorted children."""
    def node(i):
        kids, i = [], i + 1
        while s[i] == "(":
            k, i = node(i)
            kids.append(k)
        return tuple(sorted(kids)), i + 1
    t, i = node(0)
    assert i == len(s)
    return t


class Pool:
    """Interned trees: id -> sorted tuple of child ids."""

    def __init__(self):
        self.kids, self.size, self.ids, self._canon = [], [], {}, {}

    def make(self, kids):
        kids = tuple(sorted(kids))
        if kids not in self.ids:
            self.ids[kids] = len(self.kids)
            self.kids.append(kids)
            self.size.append(1 + sum(self.size[c] for c in kids))
        return self.ids[kids]

    def canon(self, t):
        if t not in self._canon:
            self._canon[t] = "(" + "".join(sorted(self.canon(c) for c in self.kids[t])) + ")"
        return self._canon[t]


def emb_small(f, t, pool, memo):
    """Does the (small, nested-tuple) tree f inf-embed into the interned tree t?"""
    key = (f, t)
    if key in memo:
        return memo[key]
    kt = pool.kids[t]
    r = any(emb_small(f, c, pool, memo) for c in kt)
    if not r and len(f) <= len(kt):
        adj = [[j for j, c in enumerate(kt) if emb_small(x, c, pool, memo)] for x in f]
        match = {}

        def aug(i, seen):
            for j in adj[i]:
                if j not in seen:
                    seen.add(j)
                    if j not in match or aug(match[j], seen):
                        match[j] = i
                        return True
            return False
        r = all(aug(i, set()) for i in range(len(f)))
    memo[key] = r
    return r


def downset(F, cap):
    """All trees with <= cap vertices avoiding every tree of F, generated size by size: every
    allowed tree of size s + 1 arises from an allowed tree of size s by adding one leaf (removing
    a leaf gives a tree that embeds into it, hence is allowed)."""
    Ft = [parse(f) for f in F]
    pool, memo, growm = Pool(), {}, {}

    def grow(t):
        """Ids of all trees obtained from t by adding one leaf somewhere."""
        if t not in growm:
            kids = list(pool.kids[t])
            leaf = pool.make(())
            out = {pool.make(kids + [leaf])}
            for j, c in enumerate(kids):
                if j and kids[j - 1] == c:
                    continue
                for c2 in grow(c):
                    out.add(pool.make(kids[:j] + [c2] + kids[j + 1:]))
            growm[t] = out
        return growm[t]

    level = [pool.make(())]
    assert not any(emb_small(f, level[0], pool, memo) for f in Ft)
    allowed = list(level)
    for s in range(2, cap + 1):
        new = set()
        for t in level:
            for u in grow(t):
                if not any(emb_small(f, u, pool, memo) for f in Ft):
                    new.add(u)
        level = sorted(new, key=pool.canon)
        allowed += level
    return pool, allowed


def is_path(pool, t):
    while pool.kids[t]:
        if len(pool.kids[t]) != 1:
            return False
        t = pool.kids[t][0]
    return True


def is_v1(pool, t):
    k = pool.kids[t]
    return len(k) == 2 and all(is_path(pool, c) for c in k)


def check(F, n, start, cap, universe, levels_hex, W, mask_hex, exclude_paths_v1=False):
    """universe: certificate's canonical strings (sorted by size, in bit order) = all trees with
    <= cap vertices avoiding F; mask_hex: the starting set (all of them, or -- for stage A of the
    last opening -- all except paths and V(1;x,y) trees, checked here); levels_hex: per level,
    lists of W hex words."""
    pool, allowed = downset(F, cap)
    by_canon = {pool.canon(t): t for t in allowed}
    mask = sum(int(x, 16) << (64 * w) for w, x in enumerate(mask_hex))
    for i, s in enumerate(universe):
        want = not exclude_paths_v1 or (s in by_canon and not is_path(pool, by_canon[s]) and not is_v1(pool, by_canon[s]))
        assert bool(mask >> i & 1) == want, "starting set differs"
    assert len(by_canon) == len(allowed) == len(universe) and set(by_canon) == set(universe), \
        "universe differs from the independently generated one"
    pos = {by_canon[s]: i for i, s in enumerate(universe)}
    lines = [f"{len(universe)} {start} {n} {cap}"]
    for i, s in enumerate(universe):
        t = by_canon[s]
        ks = [pos[c] for c in pool.kids[t]]
        assert all(k < i for k in ks), "children must come first"
        lines.append(f"{pool.size[t]} {len(ks)} " + " ".join(map(str, ks)))
    lines.append(str(W))
    lines.append(" ".join(mask_hex))
    for lev in levels_hex:
        lines.append(str(len(lev)))
        lines.extend(" ".join(row) for row in lev)
    with tempfile.NamedTemporaryFile("w", suffix=".cert", delete=False) as fh:
        fh.write("\n".join(lines) + "\n")
        path = fh.name
    return run_checkers(path)


def run_checkers(path):
    """Run the C checker (and, with TREECERT_LEAN set, the verified Lean checker) on a file.
    With TREECERT_KEEP=dir the certificate file is kept there."""
    keep = os.environ.get("TREECERT_KEEP")
    if keep:
        import shutil
        os.makedirs(keep, exist_ok=True)
        shutil.copy(path, os.path.join(keep, f"cert_{len(os.listdir(keep)):03d}.txt"))
    out = subprocess.run([EXE], stdin=open(path), capture_output=True, text=True).stdout.strip()
    assert out.startswith("OK"), out
    if os.environ.get("TREECERT_LEAN"):  # also run the verified Lean checker (lean/TreeCert)
        lo = subprocess.run([LEAN_EXE, path], capture_output=True, text=True).stdout.strip()
        assert lo.startswith("OK") and lo.split()[1] == out.split()[1], lo
        out += " | lean: " + lo
    os.unlink(path)
    return int(out.split()[1]), out


def matrix(F, cap):
    """Independent universe (canonical strings, by size then canonical order) and embedding
    matrix (numpy bool, M[a, b] = a <= b) of all trees with <= cap vertices avoiding F."""
    import numpy as np
    pool, allowed = downset(F, cap)
    pos = {t: i for i, t in enumerate(allowed)}
    n = len(allowed)
    W = (n + 63) // 64
    lines = [f"{n} 0 -1 {cap}"]
    for t in allowed:
        lines.append(f"{pool.size[t]} {len(pool.kids[t])} " + " ".join(str(pos[c]) for c in pool.kids[t]))
    lines.append(str(W))
    full = (1 << n) - 1
    lines.append(" ".join(format(full >> (64 * w) & (2**64 - 1), "x") for w in range(W)))
    out = subprocess.run([EXE], input="\n".join(lines) + "\n", capture_output=True, text=True).stdout.split("\n")
    M = np.zeros((n, n), bool)
    for a in range(n):
        words = np.array([int(x, 16) for x in out[a].split()], dtype=np.uint64)
        M[a] = np.unpackbits(words.view(np.uint8), bitorder="little")[:n].astype(bool)
    return [pool.canon(t) for t in allowed], M


def matrix_of(strings):
    """Independent embedding matrix among the given trees (bracket strings): returns
    (M, index) with M[i, j] = (tree i <= tree j) for the input order."""
    import numpy as np
    pool = Pool()

    def build(t):
        return pool.make([build(c) for c in t])
    ids = [build(parse(s)) for s in strings]
    closure = set()
    def collect(t):
        if t not in closure:
            closure.add(t)
            for c in pool.kids[t]:
                collect(c)
    for t in ids:
        collect(t)
    order = sorted(closure, key=lambda t: (pool.size[t], pool.canon(t)))
    pos = {t: i for i, t in enumerate(order)}
    n = len(order)
    W = (n + 63) // 64
    lines = [f"{n} 0 -1 0"] + [f"{pool.size[t]} {len(pool.kids[t])} " + " ".join(str(pos[c]) for c in pool.kids[t]) for t in order]
    lines += [str(W), " ".join(format(((1 << n) - 1) >> (64 * w) & (2**64 - 1), "x") for w in range(W))]
    out = subprocess.run([EXE], input="\n".join(lines) + "\n", capture_output=True, text=True).stdout.split("\n")
    sel = [pos[t] for t in ids]
    M = np.zeros((len(ids), len(ids)), bool)
    for r, a in enumerate(sel):
        words = np.array([int(x, 16) for x in out[a].split()], dtype=np.uint64)
        row = np.unpackbits(words.view(np.uint8), bitorder="little")[:n].astype(bool)
        M[r] = row[sel]
    return M
