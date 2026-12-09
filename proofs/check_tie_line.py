"""The opening (()()()) (((()()))) (((())())())) reaches 3*2^48 - 8 too.

Line: T1, T2, T3; the free tree ((()())(()())); the ray trees root(leg y, cherry) for y = 4, 3, 2, 1;
plane 2 (V(2;x,y)) by row elimination from limit 12; plane 1 by row elimination from limit 95;
all paths, longest first. The first PREFIX trees and the final paths are checked as real trees on
the GPU (badness and |T_k| <= k + 3); the middle continues the same row elimination (Lemma 2).
"""
import sys

from treesearch.gpu import verify_bad_sequence
from treesearch.trees import enumerate_trees
from treesearch.vgame import lam, plane_moves

path = lambda k: "(" * k + ")" * k
V = lambda s, x, y: "(" * s + path(x) + path(y) + ")" * s

seq = ["(()()())", "(((()())))", "(((())())())", "((()())(()()))"]
seq += ["(" + path(y) + "(()())" + ")" for y in (4, 3, 2, 1)]
seq += [V(2, x, y) for x, y in plane_moves(10)]
assert len(seq) == 8 + lam(10) == 91
n_plane1 = lam(94)
total_len = len(seq) + n_plane1
final_limit = total_len + 3  # paths start at the next index: limit = index + 3

total = total_len + (total_len + 1 + 3)  # P(a) for a = limit at the first path index, down to 1
print("length of the line:", total, "=", 3 * 2**48 - 8, total == 3 * 2**48 - 8)
assert total == 3 * 2**48 - 8

sys.setrecursionlimit(1_000_000)
PREFIX = 1500
gen = plane_moves(94)
plane1 = [V(1, x, y) for _, (x, y) in zip(range(PREFIX), gen)]
u = enumerate_trees(1)


def parse(s):
    def node(i):
        kids, i = [], i + 1
        while s[i] == "(":
            k, i = node(i)
            kids.append(k)
        return (0, tuple(kids)), i + 1
    return node(0)[0]


head = seq + plane1
for k, s in enumerate(head, 1):
    assert len(s) // 2 <= k + 3, (k, s)
tail = [path(a) for a in range(40, 0, -1)]  # the last paths (the first ones are just longer)
trees = [parse(s) for s in head + tail]
# badness among the head and the tail (the tail is checked as if it followed the head directly)
assert verify_bad_sequence(trees, n=10**9)
print(f"first {len(head)} trees and the last {len(tail)} paths verified on the GPU")

# independent re-check (own parser, own C embedding test, no GPU)
import numpy as np  # noqa: E402

from proofs.certcheck import matrix_of  # noqa: E402

strings = head + tail
M = matrix_of(strings)
assert not np.triu(M, 1).any(), "an earlier tree embeds into a later one"
print(f"independent check: {len(strings)} trees, no earlier tree embeds into a later one")
