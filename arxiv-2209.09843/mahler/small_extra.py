"""Enumerate necessary low-degree factor coefficients. Uses only Python integers."""

from itertools import product

from small import disc


def powers(P):
    vals = []
    for k in range(1, 151):
        t = -sum(c * v for c, v in zip(P[1:], reversed(vals)))
        if k < len(P):
            t -= k * P[k]
        if abs(t) * 1000**k >= (len(P) - 1) * 1619**k:
            return False
        vals.append(t)
    return True


def positive(P):
    return all(
        sum(c * i**j * 16 ** (len(P) - 1 - j) for j, c in enumerate(P)) > 0
        for i in range(1, 33)
    )


def check():
    assert 1619**2 > 1619 * 1000 + 1000**2
    for d in (3, 4):
        for a, c in product(range(-2, 3), repeat=2):
            if a >= c:
                continue
            for b in [0] if d == 3 else range(-2, 5):
                if d == 4 and (abs(a * a - 2 * b) >= 6 or abs(c * c - 2 * b) >= 6):
                    continue
                P = [1, c, a, 1] if d == 3 else [1, c, b, a, 1]
                if not all(powers(S) and positive(S) for S in (P, P[::-1])):
                    continue
                if sum(z * (-1) ** i for i, z in enumerate(P)) == 0:
                    continue
                yield P, disc(P)
