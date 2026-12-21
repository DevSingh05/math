"""Exact finite inequalities and arithmetic for the mixed factor criterion."""

from fractions import Fraction as Q
from math import gcd

from small_extra import check as hypotheses


def verify():
    phi = Q(809, 500)
    assert phi**2 < phi + 1
    # d=5 handled by a real column.
    for d in range(6, 13):
        D = (d - 1) // 2
        # f=1, or 2<=f<=D-2
        for f in range(1, max(2, D - 1)):
            N = d * (D + f * (f - 1) // 2)
            r = Q(N, N + 2)
            lhs = (1 - r) ** -2 * r ** (-N)
            if d == 7:
                assert f == 1
                lhs *= 1 - r * (1 - r)
            assert lhs < phi ** (2 * d)
    assert Q(11, 4) * (Q(13 * 13 * 13, 8) + 2) / 2 < phi**13
    assert Q(11, 4) * (Q(289**4, 16) + 2) / 2 < phi**289
    assert Q(14, 13) ** 3 < phi and Q(290, 289) ** 4 < phi
    suspects = list(hypotheses())
    assert {(tuple(P), disc) for P, disc in suspects if len(P) == 4} == {
        ((1, 0, -1, 1), -23),
        ((1, 1, 0, 1), -31),
    }
    exceptional = set()
    for P, disc in suspects:
        if len(P) == 5:
            assert disc > 0
            if gcd(disc, 23 * 31 * 229) > 1:
                exceptional.add(tuple(P))
    assert exceptional == {
        (1, 1, 0, 0, 1),
        (1, 0, 0, -1, 1),
        (1, 0, 2, -1, 1),
        (1, 1, 2, 0, 1),
    }
    print("Jensen inequalities and all", len(suspects), "low-degree candidates passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    verify()
