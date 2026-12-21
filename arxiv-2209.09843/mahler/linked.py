"""Numerical inequalities used in the linked-action arguments."""

from fractions import Fraction as Q
from math import factorial

if not __debug__:
    raise RuntimeError("Enable assertions")
phi = Q(809, 500)
assert phi * phi < 1 + phi
assert Q(11, 4) * (8 * 7 + 4) / 4 < phi**8
assert Q(9 * 8 + 4, 8 * 7 + 4) < phi
assert Q(8, 3) < sum(Q(1, factorial(j)) for j in range(6))
assert sum(Q(1, factorial(j)) for j in range(4)) + Q(5, 96) < Q(11, 4)
assert 35 <= 18 * 2
assert Q(10, 9) * Q(13, 9) * Q(27, 8) < 18
assert Q(2, 10) * Q(720, 719) < Q(24, 100)
assert Q(1_000_000 * 72**4, 1) < Q(8, 3) ** 36 / 25
assert 80 * (7000 * Q(3, 2) + 1280) < 1_000_000
assert 20 * 72**2 < Q(8, 3) ** 36 / 4
print("Linked-action inequalities passed.")
