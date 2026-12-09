import itertools

import cupy as cp
import numpy as np
import pytest

from treesearch.gpu import Searcher, TREE_limit, embedding_matrix, tree_n_limit
from treesearch.trees import embeds, enumerate_trees, is_bad_sequence


def bits(M, n):
    return np.unpackbits(cp.asnumpy(M).view(np.uint8), axis=1, bitorder="little")[:, :n].astype(bool)


@pytest.mark.parametrize("N,L", [(9, 1), (6, 2), (5, 3)])
def test_gpu_matrix_matches_cpu(N, L):
    u = enumerate_trees(N, L)
    D, U = embedding_matrix(u)
    Dm, Um = bits(D, len(u)), bits(U, len(u))
    assert (Dm.T == Um).all()
    nest = [u.to_nested(t) for t in range(len(u))]
    ref = np.array([[embeds(nest[a], nest[b]) for a in range(len(u))] for b in range(len(u))])
    assert (Dm == ref).all()


def test_known_embeddings():
    u = enumerate_trees(7, 1)
    _, U = embedding_matrix(u)
    Um = bits(U, len(u))
    e = lambda a, b: Um[u.parse(a), u.parse(b)]
    assert e("(()())", "((())(()))")
    assert not e("(()())", "((()))")
    assert not e("((()))", "(()()())")
    assert e("(()()())", "((()()()))")


def exact(N, L, limit):
    u = enumerate_trees(N, L)
    _, U = embedding_matrix(u)
    seq = Searcher(u, U, limit).run()
    assert is_bad_sequence([u.to_nested(t) for t in seq], n=None if limit(1) == 1 else limit(1) - 1)
    return len(seq), [u.to_str(t) for t in seq]


@pytest.mark.parametrize("n,expected", [(1, 2), (2, 5)])
def test_weak_tree(n, expected):
    N = expected + n + 1
    assert exact(N, 1, tree_n_limit(n, N))[0] == expected


@pytest.mark.parametrize("k,expected", [(1, 1), (2, 3)])
def test_TREE(k, expected):
    N = expected + 1
    assert exact(N, k, TREE_limit(N))[0] == expected


@pytest.mark.parametrize("N,L", [(9, 1), (6, 3)])
def test_downset_without_forbidden_is_everything(N, L):
    from treesearch.trees import enumerate_downset
    a, b = enumerate_trees(N, L), enumerate_downset(N, L)
    assert a.level_start == b.level_start
    assert {a.canon(t) for t in range(len(a))} == {b.canon(t) for t in range(len(b))}


def test_downset_matches_filter():
    from treesearch.trees import enumerate_downset
    full = enumerate_trees(10, 1)
    F = [full.to_nested(full.parse(s)) for s in ["(()()())", "((())(()))"]]
    d = enumerate_downset(10, 1, F)
    expect = {full.canon(t) for t in range(len(full)) if not any(embeds(f, full.to_nested(t)) for f in F)}
    assert {d.canon(t) for t in range(len(d))} == expect


@pytest.mark.parametrize("n,expected", [(1, 2), (2, 5)])
def test_dominance_keeps_exact_values(n, expected):
    N = expected + n + 1
    u = enumerate_trees(N, 1)
    _, U = embedding_matrix(u)
    assert len(Searcher(u, U, tree_n_limit(n, N), dominance=True).run()) == expected


def test_capped_weak3_exact_with_dominance():
    u = enumerate_trees(9, 1)
    _, U = embedding_matrix(u)
    assert len(Searcher(u, U, tree_n_limit(3, 9), dominance=True).run()) == 49


def test_gpu_matrix_wide_trees():
    from treesearch.trees import enumerate_downset
    full = enumerate_trees(5, 1)
    F = [full.to_nested(full.parse(s)) for s in ["((()()))", "((((()))))"]]  # spiders with legs <= 3
    d = enumerate_downset(40, 1, F)
    assert max(len(c) for c in d.children) > 32
    _, U = embedding_matrix(d)
    Um = bits(U, len(d))
    nest = [d.to_nested(t) for t in range(len(d))]
    import random
    rng = random.Random(1)
    for _ in range(3000):
        a, b = rng.randrange(len(d)), rng.randrange(len(d))
        assert Um[a, b] == embeds(nest[a], nest[b])
