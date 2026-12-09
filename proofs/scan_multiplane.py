"""Scan relaxed positions and report moves that beat the candidate potential."""
import itertools
import sys

from proofs.multiplane import INF, moves, phi

S = int(sys.argv[1]) if len(sys.argv) > 1 else 3
R = 5
vals = list(range(0, R + 1)) + [INF]
key = lambda r: 10**9 if r is INF else r
bad = 0
checked = 0
for rs in itertools.product(vals, repeat=S):
    if any(key(rs[i]) < key(rs[i + 1]) for i in range(S - 1)):
        continue
    for paths in (True, False):
        for c in range(0, 3):
            lo = max([0] + [s + 2 * r - c for s, r in enumerate(rs, 1) if r is not INF])
            for M in range(lo, lo + 7):
                p = phi(rs, paths, c, M)
                for mv, rs2, paths2, c2 in moves(rs, paths, c, M):
                    checked += 1
                    q = 1 + phi(rs2, paths2, c2, M + 1)
                    if q > p:
                        bad += 1
                        if bad <= 15:
                            print("VIOLATION", dict(rs=rs, paths=paths, c=c, M=M), mv, "phi", p, "after move", q)
print(f"S={S}: checked {checked} moves, {bad} violations")
