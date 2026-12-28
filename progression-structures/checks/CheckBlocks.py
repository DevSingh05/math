"""Exact arithmetic checks of the odd blocks in Lemma 4."""
from collections import defaultdict
from fractions import Fraction
from math import gcd


def assigned(a, b, k):
    # The nearest multiple minimizes the distance among the first H multiples.
    best = b
    q = 0
    pairs = {}
    for h in range(1, k // 8 + 1):
        r = (h * a) % b
        if min(r, b - r) < best:
            best = min(r, b - r)
            q = h
        if h & (h - 1) == 0:
            assert h * best <= b
            pairs[q.bit_length() - 1] = (h, q)
    assert 2 * sum(Fraction(h, q) for h, q in pairs.values()) >= (k // 8).bit_length()
    groups = defaultdict(list)
    for j, (h, q) in pairs.items():
        d = q & -q
        odd = q // d
        copies = (h + 128 * odd - 1) // (128 * odd)
        assert odd % 2 == 1 and h <= 128 * copies * odd < h + 128 * odd
        groups[d, j % 10].append((odd, copies))
    for (d, _), pairs in groups.items():
        rows = sorted(pairs, reverse=True)
        assert sum(q * c for q, c in rows) <= k
        assert all(q > 512 * r for (q, _), (r, _) in zip(rows, rows[1:]))
        yield d, rows


def verify(a, b, k, nphases):
    total = both = repeated = 0
    for d, rows in assigned(a, b, k):
        scale = b * nphases
        step = a * d * nphases

        def sign(r):
            return 1 if 4 * r <= scale or 4 * r >= 3 * scale else -1

        for index in range(nphases):
            u = b * index
            stable = []
            for q, copies in rows:
                points = [(u + step * j) % scale for j in range(q)]
                if min(min(abs(4 * r - scale), abs(4 * r - 3 * scale))
                       for r in points) * 8 * q <= scale:
                    continue
                pattern = [sign(r) for r in points]
                s = sum(pattern)
                assert s % 2
                stable.append((q, copies, pattern, s))
            pos = sum(c for _, c, _, s in stable if s > 0)
            neg = sum(c for _, c, _, s in stable if s < 0)
            chosen = [row for row in stable if (row[-1] > 0) == (pos >= neg)]
            start = lead = 0
            for q, copies, pattern, s in chosen:
                for _ in range(copies):
                    shift = (step * start) % scale
                    assert min(shift, scale - shift) * 32 * q < scale
                    actual = [sign((u + step * (start + j)) % scale) for j in range(q)]
                    assert actual == pattern
                    lead += sum(actual)
                    start += q
            assert start <= k and abs(lead) >= max(pos, neg)
            total += 1
            both += len(chosen) > 1
            repeated += any(c > 1 for _, c, _, _ in chosen)
    return total, both, repeated


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    tests = [(a,b,256,19) for b in range(1,42) for a in range(b) if gcd(a,b) == 1]
    tests.extend((a,b,65536,23) for a,b in [
        (1,3001), (987,1597), (832040,1346269), (314159,1000000),
        (355,1131), (3002,9007), (101,131071), (1121,65537)])
    results = [verify(*test) for test in tests]
    stats = [sum(v) for v in zip(*results)]
    print("Rational input cases", len(results))
    print("Step, class and phase checks", stats[0])
    print("Selections with distinct sizes", stats[1])
    print("Selections with repeated copies", stats[2])
    assert stats[1] and stats[2]
