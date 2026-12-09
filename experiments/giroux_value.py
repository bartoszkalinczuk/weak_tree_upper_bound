"""tree(3) after Giroux's opening (()()()) ((()())()), via the plane-ordered strategy."""
from treesearch.vgame import lam, plane_ordered

m = 6  # index 3 allows 3 + 3 vertices
for top in range(1, 6):
    total, M, trace = plane_ordered(m, top)
    print(f"top plane {top}: tree(3) >= {2 + total}")
    for s, M0, L in trace:
        print(f"    plane s={s}: enters at size limit {M0}, lasts lam({M0 - s}) = {L}")
print("3*2^48 - 8 =", 3 * 2**48 - 8, "  3*2^49 - 2 =", 3 * 2**49 - 2)
