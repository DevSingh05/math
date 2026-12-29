"""Weighted estimates outside the neighborhood of the second transition."""

from collections import Counter
from Joint import S, test, params


def run():
    lo, hi = 452970 * S // 1000000, 453 * S // 1000
    assert params(hi)[2].lo > 517 * S // 1000
    assert params(lo)[3].hi < 541 * S // 1000
    stack = [(0, ((lo, hi), (517 * S // 1000, 541 * S // 1000), (0, S // 2)))]
    counts = Counter()
    depth = 0
    while stack:
        n, row = stack.pop()
        if row[1][0] >= 5236 * S // 10000 and row[2][1] <= S // 1000:
            out = "local"
        else:
            try:
                out = test(*(i for x in row for i in x), False)
            except AssertionError:
                out = "split"
        if out != "split":
            counts[out] += 1
            depth = max(depth, n)
            continue
        assert n < 40
        i = max(range(3), key=lambda i: (row[i][1] - row[i][0]) * (10, 40, 1)[i])
        l, h = row[i]
        m = (l + h) // 2
        stack.extend(
            (n + 1, row[:i] + (part,) + row[i + 1 :]) for part in [(l, m), (m, h)]
        )
    print(counts, "depth", depth)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    run()
