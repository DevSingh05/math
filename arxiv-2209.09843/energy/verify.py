"""Exact checker for the integer crossing certificate in Integer.md.

Each row and price matrix has row-major order, one entry per weight pair.
No numerical optimizer or external library is used by this module.
"""


def contribution(n, row, price):
    """The crossed quadratic minus the linear term on one sum row."""
    cells = [(i // n, i % n, x) for i, x in enumerate(row) if x]
    return sum(
        u * v * price[i * n + l] * price[k * n + j]
        for i, j, u in cells
        for k, l, v in cells
    ) - sum(x * y for x, y in zip(row, price))


def verify(n, rows, certificate, forced):
    """A certificate is a list of [positive integer, integer matrix] pairs.

    At least one of the forced sum rows must occur. All such rows must
    have strictly negative total cost. All other rows have cost <= 0.
    """
    if not __debug__:
        raise RuntimeError("Use Python with assertions enabled")
    assert rows and forced and certificate
    size = len(rows[0])
    assert size % n == 0
    for multiplier, p in certificate:
        assert type(multiplier) is int and multiplier > 0
        assert len(p) == size and all(type(x) is int for x in p)
    forced = {tuple(row) for row in forced}
    checked = set()
    for row in rows:
        assert len(row) == size and all(type(x) is int and x >= 0 for x in row)
        cost = sum(c * contribution(n, row, p) for c, p in certificate)
        assert cost <= 0, (row, cost)
        if tuple(row) in forced:
            assert cost < 0, (row, cost)
            checked.add(tuple(row))
    assert checked == forced
    return True
