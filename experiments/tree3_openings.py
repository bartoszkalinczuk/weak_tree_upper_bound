"""Enumerate all non-dominated tree(3) openings of length 3 and the growth of what they leave."""
from treesearch.hybrid import growth, openings

ops, _ = openings(3, 3)
sizes = list(range(8, 15))
print(f"{len(ops)} non-dominated openings; allowed-tree counts at sizes {sizes}")
for F in ops:
    print(growth(F, sizes))
