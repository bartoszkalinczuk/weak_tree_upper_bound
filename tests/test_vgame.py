import numpy as np

from treesearch.gpu import verify_bad_sequence
from treesearch.params import v_leq, v_size, v_tree
from treesearch.trees import enumerate_trees, is_bad_sequence
from treesearch.vgame import lam, plane_moves, plane_ordered, strategy


def test_plane_moves_length_matches_lam():
    for b in range(0, 36):
        assert sum(1 for _ in plane_moves(b)) == lam(b)


def check_param(seq, m):
    body = seq[2:]
    assert all(v_size(e) <= m + k for k, e in enumerate(body))
    kind = np.array([e[0] == "V" for e in body])
    s, x, y = (np.array([e[i] if e[0] == "V" else 0 for e in body]) for i in (1, 2, 3))
    a = np.array([e[1] if e[0] == "P" else 0 for e in body])
    for j in range(1, len(body)):
        i = slice(0, j)
        if kind[j]:
            bad = (kind[i] & (s[i] <= s[j]) & (x[i] <= x[j]) & (y[i] <= y[j])) | (~kind[i] & (a[i] <= s[j] + x[j]))
        else:
            bad = ~kind[i] & (a[i] <= a[j])
        assert not bad.any(), j


def test_strategy_valid_in_parameter_model():
    for m, top in [(5, 3), (6, 3)]:
        seq = strategy(m, top)
        assert len(seq) - 2 == plane_ordered(m, top)[0]
        check_param(seq, m)


def test_strategy_valid_as_actual_trees():
    u = enumerate_trees(6)
    opening = [u.to_nested(u.parse(s)) for s in ["(()()())", "((()())())"]]
    seq = strategy(5, 3)  # smaller analogue of the real game (m=6)
    trees = opening + [u_parse(v_tree(e)) for e in seq[2:]]
    assert len(trees) == 185
    assert verify_bad_sequence(trees, n=10**9)  # sizes are checked in the parameter model
    assert not verify_bad_sequence(trees[:5] + trees[4:5], n=10**9)


def u_parse(s):
    def node(i):
        kids = []
        i += 1
        while s[i] == "(":
            k, i = node(i)
            kids.append(k)
        return (0, tuple(kids)), i + 1
    t, i = node(0)
    assert i == len(s)
    return t
