"""Exact per-plane form of the Bellman gap for a V-move, and a fast wide scan.

For a move (x, y) in plane s, with planes s..S processed S, S-1, ..., s by the plane-ordered strategy:
    Final_pre(N) - Final_post(N + 1 + K) = 2^A * D',   D' = sum_t L_t / 2^B_t - 1 - sum_t K_t
L_t = total length of plane t's rows y..top_t in the pre strategy, K_t = tokens created in plane t,
B_t = number of kept rows (rows < y) of planes processed before t, A = all kept rows of planes >= s.
Full planes use their virtual height top_t = floor((Z_t - t)/2) at entry limit Z_t (lam(L) = G(floor(L/2), L)).
"""
from fractions import Fraction

from proofs.multiplane import INF, G, W, moves, rows_tokens


def final_from(rs, s, N):
    """Limit after the plane-ordered strategy plays planes S..s (true plane offsets)."""
    for t in range(len(rs), s - 1, -1):
        N += W(t, rs[t - 1], N)
    return N


def dprime(rs, s, x, y, N, cap=10**12):
    """D' as a Fraction; once the running sum provably exceeds every token, returns a lower bound."""
    S = len(rs)
    Z, B, total, K = N, 0, Fraction(0), 0
    Kmax = 1 + sum(rows_tokens(rs[t - 1], x, y) for t in range(s, S + 1))
    for t in range(S, s - 1, -1):
        r = rs[t - 1]
        top = (Z - t) // 2 if r is INF else r
        n = max(0, top - y + 1)
        d = Z - t - 2 * top
        if n and n - B > 64:  # term alone is > 2^60 >= cap: no need for exact arithmetic
            return Fraction(cap)
        L = (2**n - 1) * (d + 3) - 2 * n if n else 0
        total += Fraction(L, 2**B)
        K += rows_tokens(r, x, y)
        if total - Kmax > cap:
            return Fraction(cap)
        kept = min(top, y - 1)
        Z += G(top, Z - t) if top >= 0 else 0
        B += kept
    return total - 1 - K


def check_identity(vals=(0, 1, 2, 3, INF), span=6):
    import itertools
    key = lambda r: 99 if r is INF else r
    for rs in itertools.product(vals, repeat=3):
        if any(key(rs[i]) < key(rs[i + 1]) for i in range(2)):
            continue
        lo = max([0] + [t + 2 * r for t, r in enumerate(rs, 1) if r is not INF])
        for N in range(lo, lo + span):
            for mv, rs2, paths2, c2 in moves(rs, False, 0, N):
                if mv[0] != "V":
                    continue
                _, s, x, y = mv
                pre = final_from(rs, s, N)
                post = final_from(rs2, s, N + 1 + c2)
                dp = dprime(rs, s, x, y, N)
                assert (pre - post > 0) == (dp > 0) and (pre - post == 0) == (dp == 0), (rs, mv, N)
    print("identity sign check OK")


def scan(R, Nmax, full_ok=lambda rs, N: True):
    """Minimum of D' over V-moves for strips <= R (and full planes when full_ok) and N <= Nmax."""
    import itertools
    vals = list(range(R + 1)) + [INF]
    key = lambda r: 10**9 if r is INF else r
    worst = {}
    for rs in itertools.product(vals, repeat=3):
        if any(key(rs[i]) < key(rs[i + 1]) for i in range(2)):
            continue
        lo = max([0] + [t + 2 * r for t, r in enumerate(rs, 1) if r is not INF])
        for N in range(lo, Nmax + 1):
            if INF in rs and not full_ok(rs, N):
                continue
            for s in range(1, 4):
                top = (N - s) // 2 if rs[s - 1] is INF else rs[s - 1]
                for y in range(1, top + 1):
                    for x in range(y, N - s - y + 1):
                        dp = dprime(rs, s, x, y, N)
                        k = (rs, s)
                        if k not in worst or dp < worst[k][0]:
                            worst[k] = (dp, x, y, N)
                        assert dp >= 0, (rs, s, x, y, N, dp)
    return worst


if __name__ == "__main__":
    import sys
    import time
    t0 = time.time()
    check_identity(vals=(0, 1, 2, 3), span=8)
    check_identity(vals=(0, 1, INF), span=3)
    print(f"identity checks {time.time() - t0:.0f}s", flush=True)
    R, Nmax = int(sys.argv[1]), int(sys.argv[2])
    w = scan(R, Nmax, full_ok=lambda rs, N: N <= (12 if rs.count(INF) >= 2 else Nmax))
    tight = sorted(w.items(), key=lambda kv: kv[1][0])[:10]
    print(f"no negative D' (strips <= {R}, N <= {Nmax}); tightest:")
    for k, v in tight:
        print("   ", k, float(v[0]), "at x,y,N =", v[1:])
