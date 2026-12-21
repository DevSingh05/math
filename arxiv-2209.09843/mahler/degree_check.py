"""The finite base-degree check for Whole.md, using Python integers only."""

from math import gcd, isqrt, factorial
from fractions import Fraction as Q
from collections import defaultdict, Counter


def discs(d):
    # One orientation per reciprocal pair, before optional removal of Phi_3.
    for n in (d, d + 2):
        for u in range(1, (n + 1) // 2):
            if gcd(u, n) != 1:
                continue
            trimmed = len({0, u % 3, n % 3}) == 3
            if trimmed != (n == d + 2):
                continue
            v = n - u
            delta = (-1) ** (n * (n - 1) // 2) * (n**n - (-1) ** n * u**u * v**v)
            yield (u, n), (-3 if trimmed else 1) * delta


def check():
    sizes = Counter()
    bad = []
    for d in range(5, 289):
        classes = defaultdict(list)
        for item, x in discs(d):
            assert x
            classes[1 if x > 0 else -1].append((item, x))
        # x and y have the same square class iff their product is a square.
        for group in classes.values():
            bins = []
            for item, x in group:
                for y, items in bins:
                    z = x * y
                    if isqrt(z) ** 2 == z:
                        items.append(item)
                        break
                else:
                    bins.append((x, [item]))
            for x, items in bins:
                sizes[len(items)] += 1
                if len(items) > 1:
                    bad.append((d, items))
    print("Square class size distribution", dict(sizes))
    print("Exceptions", bad[:10], len(bad))
    assert not bad and sizes == {1: 12688}
    # Elementary rational log bounds in the large-degree argument
    assert sum(Q(1, factorial(i)) for i in range(6)) > Q(8, 3)
    assert Q(8, 3) ** 14 > 5 * 144**2
    assert Q(8, 3) ** 18 > 5 * 144**3
    assert sum(Q(7, 5) ** i / factorial(i) for i in range(6)) > 4
    # phi > 809/500, log(phi) = 2 atanh((phi-1)/(phi+1)).
    assert Q(809, 500) ** 2 < 1 + Q(809, 500)
    z = Q(309, 1309)
    assert 2 * (z + z**3 / 3) > Q(48, 100)
    assert Q(1, 8) + Q(7, 12) * Q(7, 5) < 2 * Q(48, 100)
    # asinh(1/4) ≥ (1/4)/sqrt(1+1/16) > 1/5
    assert 17 < 25
    print("All large-degree numerical inequalities passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    check()
