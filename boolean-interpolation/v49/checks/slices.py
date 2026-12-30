"""Check both restriction inequalities for optimized scores.

Each site has a designated binary line with a prescribed deficit in
eighths of a bit, and an independent uniform complementary form.
Only the designated line need be considered at that site.
"""
from itertools import combinations, product
from math import comb
from random import Random


def rank_of_rows(rows):
    pivots = {}
    for row in rows:
        while row:
            j = row.bit_length()
            if j not in pivots:
                pivots[j] = row
                break
            row ^= pivots[j]
    return len(pivots)


def capacities(pat, n):
    # Minimize eight times the tested rank plus foregone deficit.
    out = [0]
    for degree in range(n):
        rows = []
        for x, (line, weight) in enumerate(pat):
            row = sum(line << (2 * m) for m in range(1 << n)
                      if (x & m) == m and m.bit_count() <= degree)
            rows.append((row, weight))
        total = sum(weight for row, weight in rows)
        out.append(min(8 * rank_of_rows(row for row, weight in subset)
                       + total - sum(weight for row, weight in subset)
                       for size in range(len(rows) + 1)
                       for subset in combinations(rows, size)))
    out.append(sum(weight for line, weight in pat))
    return out


def compare(pat, w):
    full = capacities(pat, w)
    for n in range(1, w):
        t = w - n
        sliced = [0] * (n + 2)
        for base in combinations(range(w), n):
            rest = [j for j in range(w) if j not in base]
            for flags in product((0, 1), repeat=t):
                start = sum(f << j for f, j in zip(flags, rest))
                vals = [pat[start + sum(((x >> i) & 1) << j
                                        for i, j in enumerate(base))]
                        for x in range(1 << n)]
                part = capacities(vals, n)
                sliced = [x + y for x, y in zip(sliced, part)]
        for k in range(n):
            rhs = sum(comb(l, k) * comb(w - l - 1, n - k - 1) * full[l + 1]
                      for l in range(k, k + t + 1))
            assert sliced[k + 1] >= rhs
        for l in range(w + 1):
            rhs = sum(comb(t, i) * sliced[max(0, min(l - i + 1, n + 1))]
                      for i in range(t + 1))
            assert (full[l + 1] << t) * comb(w, n) >= rhs
        assert sliced[-1] == full[-1] * comb(w, n)


if __name__ == '__main__':
    rng = Random(1009)
    count = 0
    for n, num in ((2, 200), (3, 160), (4, 2)):
        for _ in range(num):
            compare([(rng.randrange(1, 4), rng.randrange(9))
                     for _ in range(1 << n)], n)
            count += n - 1
    print(count, "optimized capacity comparisons passed")
