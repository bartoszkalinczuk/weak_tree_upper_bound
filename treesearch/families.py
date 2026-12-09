"""Decompose a thin down-set of rooted trees into families: skeleton (unary chains contracted) +
chain lengths. A tree is written as (chain, children) where chain counts the vertices of the maximal
unary path starting at the node (the node itself included, >= 1) and children are the subtrees
hanging below the last vertex of that path (0 or >= 2 of them)."""
from collections import defaultdict

from .trees import enumerate_downset


def chain_form(u, t):
    n = 1
    while len(u.children[t]) == 1:
        t = u.children[t][0]
        n += 1
    kids = sorted((chain_form(u, c) for c in u.children[t]), key=repr, reverse=True)
    return (n, tuple(kids))


def shape(cf):
    """Skeleton with chain lengths replaced by placeholders; children sorted canonically."""
    n, kids = cf
    return ("#", tuple(sorted((shape(k) for k in kids), key=repr)))


def lengths(cf):
    """Chain lengths in a canonical order (children sorted by shape, then by lengths, descending)."""
    n, kids = cf
    ks = sorted(kids, key=lambda k: (repr(shape(k)), lengths(k)), reverse=True)
    out = [n]
    for k in ks:
        out += lengths(k)
    return tuple(out)


def fmt_shape(sh):
    _, kids = sh
    return "#" if not kids else "#<" + ",".join(fmt_shape(k) for k in kids) + ">"


def families(F, N, labels=1):
    """Group the trees of the down-set (avoiding F, size <= N) by skeleton; for each skeleton report
    the number of trees at size N and which chain coordinates are unbounded (reach >= N/3)."""
    d = enumerate_downset(N, labels, F)
    fam = defaultdict(list)
    for t in range(len(d)):
        cf = chain_form(d, t)
        fam[fmt_shape(shape(cf))].append((d.size[t], lengths(cf)))
    out = {}
    for sh, items in fam.items():
        dim = len(items[0][1])
        mx = [max(l[i] for _, l in items) for i in range(dim)]
        unb = [i for i in range(dim) if mx[i] >= N // 3]
        atN = sum(1 for s, _ in items if s == N)
        offset = min(s - sum(l) for s, l in items)
        out[sh] = dict(count=len(items), atN=atN, maxlen=mx, unbounded=unb, offset=offset)
    return out


def components(F, N=30):
    """Split the down-set into components for the relaxed game: for each skeleton and each value of
    its bounded chain coordinates, a 2D part (triangle if the two free coordinates are sorted lengths
    of isomorphic siblings, else quadrant), a 1D ray, or finitely many tokens. Returns a list of
    (kind, offset) with kind in {'tri', 'quad', 'ray', 'tok'} plus the paths (offset 0)."""
    d = enumerate_downset(N, 1, F)
    fam = defaultdict(list)
    for t in range(len(d)):
        cf = chain_form(d, t)
        fam[fmt_shape(shape(cf))].append((d.size[t], lengths(cf)))
    comps = []
    for sh, items in fam.items():
        if sh == "#":
            comps.append(("paths", 0))
            continue
        dim = len(items[0][1])
        big = N // 3
        unb = [i for i in range(dim) if max(l[i] for _, l in items) >= big]
        groups = defaultdict(list)
        for s, l in items:
            key = tuple(l[i] if i not in unb else None for i in range(dim))
            groups[key].append((s, l))
        for key, its in groups.items():
            free = [i for i in unb]
            off = min(s - sum(l[i] for i in free) for s, l in its)
            # which free coordinates are really unbounded within this group
            fr = [i for i in free if max(l[i] for _, l in its) >= big]
            if len(fr) == 2:
                i, j = fr
                sym = all(l[i] >= l[j] for _, l in its) or all(l[j] >= l[i] for _, l in its)
                # domain check: every (a, b) with a + b + off <= N present (else a cross of rays)
                pts = {(l[i], l[j]) for _, l in its}
                full = all(((a, b) in pts) or (sym and (b, a) in pts) for a in range(1, 6) for b in range(1, 6)
                           if (not sym or a >= b) and a + b + off <= N)
                if full:
                    comps.append(("tri" if sym else "quad", off))
                else:
                    comps.append(("cross?", off))
            elif len(fr) == 1:
                i = fr[0]
                comps.append(("ray", min(s - l[i] for s, l in its)))
            else:
                comps.append(("tok", len(its)))
    return comps


CAPC = 7  # chain lengths beyond the size of every forbidden tree (<= 6) do not affect membership


def component_members(F, N=30):
    """Like components(), but returns (kind, offset, members) where members maps tree id -> the
    coordinates used by the relaxed model: tri/quad -> (a, b), ray -> (a,), tok -> (), paths -> (a,).
    Crosses are split into rays (one per bounded value of the other coordinate) and tokens."""
    d = enumerate_downset(N, 1, F)
    fam = defaultdict(list)
    for t in range(len(d)):
        cf = chain_form(d, t)
        fam[fmt_shape(shape(cf))].append((t, d.size[t], lengths(cf)))
    comps = []
    for sh, items in fam.items():
        if sh == "#":
            comps.append(("paths", 0, {t: (l[0],) for t, s, l in items}))
            continue
        dim = len(items[0][2])
        unb = [i for i in range(dim) if max(l[i] for _, _, l in items) >= CAPC]
        groups = defaultdict(list)
        for t, s, l in items:
            groups[tuple(None if i in unb else l[i] for i in range(dim))].append((t, s, l))
        for key, its in groups.items():
            fr = [i for i in unb if max(l[i] for _, _, l in its) >= CAPC]
            if len(fr) == 2:
                i, j = fr
                pts = {(l[i], l[j]) for _, _, l in its}
                sym = all(a >= b for a, b in pts) or all(b >= a for a, b in pts)
                if sym and not all(a >= b for a, b in pts):
                    i, j = j, i
                    pts = {(b, a) for a, b in pts}
                if (CAPC, CAPC) in pts or (sym and (CAPC, 1) in pts and (CAPC, CAPC) in pts):
                    off = min(s - l[i] - l[j] for _, s, l in its)
                    comps.append(("tri" if sym else "quad", off, {t: (l[i], l[j]) for t, s, l in its}))
                    continue
                # cross: rays in i for fixed small l[j] where l[i] is unbounded, rays in j likewise
                rays_i = sorted({b for a, b in pts if a >= CAPC})
                rays_j = sorted({a for a, b in pts if b >= CAPC})
                used = set()
                for b0 in rays_i:
                    mem = {t: (l[i],) for t, s, l in its if l[j] == b0 and t not in used}
                    used |= set(mem)
                    off = min(s - l[i] for t, s, l in its if t in mem)
                    comps.append(("ray", off, mem))
                for a0 in rays_j:
                    mem = {t: (l[j],) for t, s, l in its if l[i] == a0 and t not in used}
                    used |= set(mem)
                    off = min(s - l[j] for t, s, l in its if t in mem)
                    comps.append(("ray", off, mem))
                rest = [t for t, s, l in its if t not in used]
                if rest:
                    comps.append(("tok", len(rest), {t: () for t in rest}))
            elif len(fr) == 1:
                i = fr[0]
                comps.append(("ray", min(s - l[i] for _, s, l in its), {t: (l[i],) for t, s, l in its}))
            else:
                comps.append(("tok", len(its), {t: () for t, s, l in its}))
    return comps, d
