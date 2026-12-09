"""Inequalities used in proofs/rays.md (sympy identities + small-range checks)."""
import sympy as sp

N, s, y, yp, k, z, ck, c = sp.symbols("N s y yp k z ck c", integer=True, positive=True)

# V(3;2,1): Z0 = 2N - 3 + ck, x' = Z0 - s - y, actual tokens per row <= N - s - y - yp.
Z0 = 2 * N - 3 + ck
assert sp.expand((Z0 - s - y - yp) - 2 * (N - s - y - yp) - (s + y + yp - 3 + ck)) == 0
# ray move: N + z - 4 <= 2N - 3 whenever z <= N + 1; killer token: 2N - 3 >= N for N >= 3.
# path move: 2 Z0 - N - ck = 3N - 6 + ck.
assert sp.expand(2 * Z0 - N - ck - (3 * N - 6 + ck)) == 0

# V(2;3,1): Z = 2^k (N - 2) + 2.
Z = 2**k * (N - 2) + 2
assert sp.simplify((Z - s - y - yp) - 2**k * (N - s - y - yp) - (2**k - 1) * (s + y + yp - 2)) == 0
# ray move: R_(k-1)(N + z - 3) <= R_k(N) for z <= N.
for kk in range(1, 6):
    for NN in range(3, 60):
        for zz in range(4, NN + 1):
            assert 2 ** (kk - 1) * (NN + zz - 3 - 2) + 2 <= 2**kk * (NN - 2) + 2
        # path move core: 2^(k+1)(N-2) + 4 >= 2N + k(N-3)
        assert 2 ** (kk + 1) * (NN - 2) + 4 >= 2 * NN + kk * (NN - 3)
        # no positive actual row: row y alone gives Z - s - 2y >= 2^k - 1 when s + 2y <= N
        assert 2**kk * (NN - 2) + 2 - NN >= 2**kk - 1
print("ray inequalities OK")
