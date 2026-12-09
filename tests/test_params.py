import numpy as np

from treesearch.gpu import embedding_matrix
from treesearch.params import v_tree, v_universe
from treesearch.trees import enumerate_downset, enumerate_trees

GIROUX_T1_T2 = ["(()()())", "((()())())"]


def test_v_family_is_exactly_what_giroux_opening_leaves():
    N = 22
    u = enumerate_trees(6)
    d = enumerate_downset(N, 1, [u.to_nested(u.parse(s)) for s in GIROUX_T1_T2])
    pu = v_universe(N)
    canon_of = {d.canon(t): t for t in range(len(d))}
    ids = [canon_of[d.canon(d.parse(v_tree(e)))] for e in pu.elems]
    assert sorted(ids) == list(range(len(d)))  # bijection between the family and the down-set
    _, U = embedding_matrix(d)
    tree_up = np.unpackbits(U.get().view(np.uint8), axis=1, bitorder="little")[:, : len(d)].astype(bool)
    assert (tree_up[np.ix_(ids, ids)] == pu.matrix()).all()
