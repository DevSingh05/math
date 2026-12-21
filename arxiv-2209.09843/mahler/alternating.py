"""Exact arithmetic and finite graph checks for Alternating.md and Packing.md."""

from fractions import Fraction as Q
from itertools import combinations
from math import factorial

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
assert 7 * Q(7, 6) ** 6 < Q(41, 25) ** 6
assert Q(11, 4) * Q(23, 2) < Q(41, 25) ** 7
assert 17 > (Q(41, 25) * 8 - 9) ** 2
assert 1 + Q(2, 6) < Q(41, 25)
# Truncated exponential with a geometric bound on the terms from 1/4! on.
assert sum(Q(1, factorial(i)) for i in range(4)) + Q(1, 24) / (1 - Q(1, 5)) < Q(11, 4)
assert factorial(6) > 3**2 * factorial(3)
assert 4 * 3 * 2 > 3 * 2
cycle = [{1, 2}, {3, 4}, {1, 5}, {2, 3}, {4, 5}]
assert all(not a & b for a, b in zip(cycle, cycle[1:] + cycle[:1]))
for a, b in combinations(map(set, combinations(range(5), 2)), 2):
    assert not a & b or len(a | b) == 3
s = Q(17, 40)
assert s * (1 + s + s * s) > (1 - s * s) ** 2
assert s / (2 * (1 + s)) < Q(15, 100)
assert s < Q(66, 100) ** 2 and 3 * s * Q(15, 100) < Q(192, 1000)
assert 1 - s - Q(192, 1000) == Q(383, 1000)
assert Q(66, 100) ** 5 / (1 - Q(66, 100)) < Q(37, 100)
for a in range(1, 5):
    assert 4 * a * a < 5 * a * a < (1 + 2 * a) ** 2
print(
    "Alternating-factor bounds, pair graph and reciprocal quartic certificate passed."
)
