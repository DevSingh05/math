"""Finite binomial and shuffle comparisons for restrictions of local pair tests."""
from itertools import combinations, product
from math import comb
from random import Random


def ranks(rows, n):
    # Insert tested monomial columns by increasing degree.
    pivots, cumulative = {}, [0]
    for k in range(n + 1):
        for support in combinations(range(n), k):
            monomial = sum(1 << i for i in support)
            for component in (1, 2):
                col = sum(1 << i for i, (x, row) in enumerate(rows)
                          if (x & monomial) == monomial and row & component)
                while col:
                    j = col.bit_length()
                    if j not in pivots:
                        pivots[j] = col
                        break
                    col ^= pivots[j]
        cumulative.append(len(pivots))
    return cumulative


def rows_of(pat):
    return [(i, r) for i, s in enumerate(pat)
            for r in ((1, 2) if s == 4 else (s,)) if r]


def check(pat, w, n):
    t = w - n
    full = ranks(rows_of(pat), w)
    sliced = [0] * (n + 2)
    for base in combinations(range(w), n):
        rest = [j for j in range(w) if j not in base]
        for flags in product((0, 1), repeat=t):
            x0 = sum(a << j for a, j in zip(flags, rest))
            vals = [pat[x0 + sum(((x >> i) & 1) << j for i, j in enumerate(base))]
                    for x in range(1 << n)]
            part = ranks(rows_of(vals), n)
            sliced = [x + y for x, y in zip(sliced, part)]
    # g has denominator 2^w binom(w,n), and L+1 is the (k+1)th base index.
    for k in range(n):
        rhs = sum(comb(l, k) * comb(w - l - 1, n - k - 1) * full[l + 1]
                  for l in range(k, k + t + 1))
        assert sliced[k + 1] >= rhs
    for l in range(w + 1):
        rhs = sum(comb(t, i) * sliced[max(0, min(l - i + 1, n + 1))]
                  for i in range(t + 1))
        assert (full[l + 1] << t) * comb(w, n) >= rhs
    assert sliced[-1] == comb(w, n) * full[-1]


def mean_checks(w, n):
    t = w - n
    full = [sum(comb(w, i) for i in range(l + 1)) for l in range(w + 1)]
    small = [sum(comb(n, i) for i in range(k + 1)) for k in range(n + 1)]
    for k in range(n):
        weights = [(l, comb(l, k) * comb(w - l - 1, n - k - 1))
                   for l in range(k, k + t + 1)]
        assert sum(v for _, v in weights) == comb(w, n)
        assert sum(v * full[l] for l, v in weights) == comb(w, n) * (small[k] << t)
    for l in range(w + 1):
        assert sum(comb(t, i) * small[min(l - i, n)]
                   for i in range(min(l, t) + 1)) == full[l]


def run():
    rng = Random(1944)
    count = 0
    for w in range(2, 33):
        for n in range(1, w):
            mean_checks(w, n)
            if w <= 6:
                patterns = product(range(5), repeat=4) if w == 2 else (
                    [rng.randrange(5) for _ in range(1 << w)]
                    for _ in range({3: 500, 4: 160, 5: 80, 6: 30}[w]))
                for pattern in patterns:
                    check(pattern, w, n)
                    count += 1
    print("Mean identities through 32 variables")
    print(count, "test family and dimension comparisons passed")


if __name__ == "__main__":
    run()
