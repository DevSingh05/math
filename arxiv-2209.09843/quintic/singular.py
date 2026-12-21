"""Exact elimination on the 2:3 branch in Singular.md. Run without -O."""

from itertools import product
from collections import Counter
from sympy import Poly, Symbol, ZZ

x = Symbol("x")
one = Poly(1, x, domain=ZZ)
a = Poly(x, x, domain=ZZ)
b = one - a
zero = one - one
choices = range(3)


def check():
    count = Counter()
    first = [(zero, zero), (a, zero), (zero, one)]
    for l, h in [(0, 0), (0, 1), (1, 0)]:
        # v = V - u
        V = one - h * a - l * b
        for A4, A5, B5 in product(choices, choices, range(4)):
            c, d = first[A4]
            # w = W + e u
            W = one - a * b - c - l * V
            e = l - h - int(d == one)
            second = [(zero, zero), (b, zero), (V, -one), (W, e * one)]
            # At 5g: ub+av+h A4+l w+A5+B5=1. Solve D u=N.
            D = b - a + h * d + l * e * one + first[A5][1] + second[B5][1]
            N = one - a * V - h * c - l * W - first[A5][0] - second[B5][0]
            assert D.degree() == 1 and D.LC() == -2
            X = [r * D + t * N for r, t in first]
            Y = [r * D + t * N for r, t in second]
            assert (X[2] + Y[2]) + h * X[1] + l * Y[1] == D
            assert D * (Y[3] + X[A4] + h * X[2] + l * Y[2]) + X[1] * Y[1] == D**2
            assert X[2] * b + a * Y[2] + h * X[A4] + l * Y[3] + X[A5] + Y[B5] == D
            if N.rem(D, auto=True).is_zero:
                assert N.is_zero or N.degree() <= 2
                count["affine"] += 12
                continue
            # At 6g, clear D^2.
            base = (
                X[2] * Y[2]
                + X[A4] * Y[1]
                + X[1] * Y[3]
                + D * (h * X[A5] + l * Y[B5] - D)
            )
            for A6, B6 in product(choices, range(4)):
                poly = base + D * (X[A6] + Y[B6])
                assert poly.degree() == 5 and poly.LC() == 4
                assert any(int(coefficient) % 2 for coefficient in poly.all_coeffs())
                count["parity"] += 1
    assert count == {"affine": 648, "parity": 648}
    print("2:3 branch:", dict(count))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    check()
