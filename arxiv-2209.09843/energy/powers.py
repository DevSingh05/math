"""Short exact certificates for two families of label weights in Integer.md."""

from itertools import combinations

from verify import contribution, verify

# A table entry is a positive multiplier followed by a row-major 3 by 4 matrix.
CERTS = {
    6: [
        (7, [1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0]),
        (1, [1, 0, 1, 0, 1, 0, 1, -1, 1, -3, 0, -3]),
        (2, [0, 1, 2, 0, 0, 1, 0, -1, 1, 0, 0, -3]),
        (6, [1, 2, 0, -1, 1, 0, 0, -3, 1, -2, -1, -3]),
        (3, [1, 1, 0, 1, 1, 0, -3, -1, 1, 0, -2, -3]),
        (6, [1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0]),
        (6, [0, 0, 0, 0, 0, 1, 1, -1, 1, 0, -2, -3]),
    ],
    1: [
        (1, [1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0]),
        (4, [1, 1, 0, -1, 1, 0, 0, -2, 1, -1, 0, -3]),
        (1, [1, 1, 0, 0, 0, 0, 0, -3, 1, 0, -1, -3]),
        (1, [1, 1, 0, 1, 1, 0, 0, -2, 1, 0, -3, -3]),
        (2, [0, 0, 0, 0, 0, 1, 0, -1, 1, -1, 0, -3]),
        (1, [0, 1, 0, 0, 1, 0, -1, 0, 0, 0, 0, 0]),
    ],
}

ONE = (1, 0, 0)


def power(e):
    """Coordinates of t^e for t^3=1-t^2."""
    x, y, z = ONE
    for _ in range(e):
        x, y, z = z, x, y - z
    return (x, y, z)


def det(A, B, C):
    a, b, c = A
    d, e, f = B
    g, h, i = C
    return a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)


def label_rows(exps):
    """Enumerate unit total rows using the strict lower bound 3/4<t<1."""
    V = list(map(power, exps))
    order = sorted(range(len(V)), key=lambda i: -exps[i])
    I = next(
        triple for triple in combinations(order, 3) if det(*(V[j] for j in triple))
    )
    J = [j for j in reversed(order) if j not in I]
    A, B, C = [V[i] for i in I]
    D = det(A, B, C)
    row = [0] * len(V)
    maxe = max(exps)
    prices = [3**e * 4 ** (maxe - e) for e in exps]

    def step(pos, res, T):
        if pos == len(J):
            nums = (det(T, B, C), det(A, T, C), det(A, B, T))
            if any(v % D or v * D < 0 for v in nums):
                return
            for j, v in zip(I, nums):
                row[j] = v // D
            assert tuple(sum(n * w[i] for n, w in zip(row, V)) for i in range(3)) == ONE
            yield tuple(row)
            return
        j = J[pos]
        for n in range(res // prices[j] + 1):
            row[j] = n
            yield from step(
                pos + 1, res - n * prices[j], tuple(t - n * v for t, v in zip(T, V[j]))
            )

    return list(step(0, 4**maxe, ONE))


def check():
    assert power(3) == (1, 0, -1)
    assert power(7) == (-1, 0, 2)
    for k, cert in CERTS.items():
        exps = [i + j for i in (0, 2, 7) for j in (0, 3, k, 9)]
        rows = label_rows(exps)
        assert len(rows) == {1: 172, 6: 439}[k]
        first = [
            r
            for r in rows
            if not r[0] and all(r[4 * i + j] == 0 for i in (1, 2) for j in (1, 2, 3))
        ]
        assert len(first) == 2
        assert all(sum(r[1:4]) > 0 and r[4] + r[8] > 0 for r in first)
        verify(4, rows, cert, first)
        assert all(sum(c * contribution(4, r, p) for c, p in cert) == -2 for r in first)
        print(
            "third B exponent",
            k,
            "rows",
            len(rows),
            "matrices",
            len(cert),
            "initial costs -2,-2",
        )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check()
