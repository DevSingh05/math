"""Integer certificates for Small.md."""

from itertools import permutations
from math import gcd, isqrt, prod


def disc(coeff):
    # Monic polynomial in descending order. Resultant with derivative.
    d = len(coeff) - 1
    p = [c * (d - i) for i, c in enumerate(coeff[:-1])]
    S = [[0] * i + coeff + [0] * (d - 2 - i) for i in range(d - 1)]
    S.extend([[0] * i + p + [0] * (d - 1 - i) for i in range(d)])

    def sign(t):
        return (-1) ** sum(x > y for i, x in enumerate(t) for y in t[i + 1 :])

    return (-1) ** (d * (d - 1) // 2) * sum(
        sign(t) * prod(S[i][j] for i, j in enumerate(t))
        for t in permutations(range(2 * d - 1))
    )


def check():
    assert [
        (u, v)
        for v in range(3, 7)
        for u in range(1, (v + 1) // 2)
        if gcd(u, v) == 1 and v - 2 * int(len({0, u % 3, v % 3}) == 3) < 5
    ] == [(1, 3), (1, 4), (1, 5)]
    polys = [[1, 0, 1, 1], [1, -1, 0, 1], [1, 0, 0, 1, 1]]
    assert [disc(p) for p in polys] == [-31, -23, 229]
    assert [
        sum(polys[1][j] for j in range(4) if 0 <= i - j <= 2) for i in range(6)
    ] == [1, 0, 0, 0, 1, 1]
    certs = [
        (0, 2, 47, [25, 34, 35]),
        (0, 3, 67, [13, 58, 63]),
        (1, 2, 59, [7, 9, 44]),
        (1, 3, 211, [87, 160, 176]),
        (2, 2, 193, [42, 45, 48, 58]),
        (2, 3, 193, [42, 45, 48, 58]),
    ]
    for q in [31, 23, 229] + [z[2] for z in certs]:
        assert all(q % i for i in range(2, isqrt(q) + 1))
    for i, p, q, R in certs:
        assert (q - 1) % p == 0
        assert [
            x
            for x in range(q)
            if sum(c * pow(x, j, q) for j, c in enumerate(reversed(polys[i]))) % q == 0
        ] == R
        assert len(R) == len(polys[i]) - 1
        assert len({pow(x, (q - 1) // p, q) for x in R}) > 1
    print("Three bases, discriminants, and six power-residue tests passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    check()
