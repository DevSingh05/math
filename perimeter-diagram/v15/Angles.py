"""Exact angle-sum comparison in Section 17, for rational data.

A vector is a nonzero pair of rationals. Each arc is described by
two normal vectors, from start to finish counterclockwise (less
than a full turn). Equal rays encode a zero angle. A list has two
parts, for radii B and 1. This module only compares values. It does
not enumerate the semialgebraic cells or check geometric feasibility.
"""

from fractions import Fraction as F


def ray(pair):
    x, y = pair
    if not all(type(z) in (int, F) for z in (x, y)):
        raise TypeError("Use integer or Fraction coordinates")
    if x == y == 0:
        raise ValueError("The zero vector has no direction")
    return x, y


def half(u):
    x, y = u
    return int(y < 0 or (y == 0 and x < 0))


def order(u, v):
    """Compare arguments in [0, 2 pi)."""
    if half(u) != half(v):
        return half(u) - half(v)
    det = u[0] * v[1] - u[1] * v[0]
    return int(det < 0) - int(det > 0)


def product(u, v):
    x, y = u
    a, b = v
    return x * a - y * b, x * b + y * a


def turn(start, finish):
    x, y = ray(start)
    return 0, product((x, -y), ray(finish))


def add(left, right):
    i, a = left
    j, b = right
    ab = product(a, b)
    # A wrap occurs exactly when the new principal angle is smaller.
    return i + j + int(order(ab, a) < 0), ab


ZERO = (0, (1, 0))


def stretch(weight, angle):
    total = ZERO
    while weight:
        if weight % 2:
            total = add(total, angle)
        weight //= 2
        if weight:
            angle = add(angle, angle)
    return total


def value(B, arcs):
    if type(B) not in (int, F) or B <= 1:
        raise ValueError("B must be rational and greater than one")
    large, unit = arcs
    total = ZERO
    for group, weight in ((large, B.numerator), (unit, B.denominator)):
        acc = ZERO
        for start, finish in group:
            acc = add(acc, turn(start, finish))
        total = add(total, stretch(weight, acc))
    return total


def compare(B, left, right):
    """Return +1, 0 or -1 according as the left value is greater, equal or less."""
    i, a = value(B, left)
    j, b = value(B, right)
    return int(i > j) - int(i < j) if i != j else order(a, b)


def verify():
    directions = [(1, 0), (1, 1), (0, 1), (-1, 1), (-1, 0), (-1, -1), (0, -1), (1, -1)]
    checks = 0
    for m, n in ((3, 2), (9, 4), (23, 17)):
        for i, a in enumerate(directions):
            for j, b in enumerate(directions):
                large = [(a, b)]
                unit = [(b, a)]
                turns, direction = value(F(m, n), (large, unit))
                k = m * ((j - i) % 8) + n * ((i - j) % 8)
                if turns != k // 8 or order(direction, directions[k % 8]):
                    raise ArithmeticError((m, n, i, j))
                checks += 1
    arc = [((1, 0), (F(3, 5), F(4, 5)))]
    for count in (2, 3, 4):
        if compare(F(3, 2), (2 * arc, []), ([], count * arc)) != 3 - count:
            raise ArithmeticError(count)
    print(checks, "tests on eighth-turn rays and three rational comparisons passed")


if __name__ == "__main__":
    verify()
