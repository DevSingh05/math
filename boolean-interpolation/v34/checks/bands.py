"""Check selector layers and the comparison with a product of slice codes."""
from math import comb
from random import Random


def rank(columns, mask):
    pivots = {}
    for column in columns:
        value = column & mask
        while value:
            index = value.bit_length()
            if index not in pivots:
                pivots[index] = value
                break
            value ^= pivots[index]
    return len(pivots)


def columns(n):
    return [sum(1 << x for x in range(1 << n) if (x & i) == i)
            for i in range(1 << n)]


def cutoffs(cols, n):
    return {j: [c for i, c in enumerate(cols) if i.bit_count() <= j]
            for j in range(n + 1)}


def size(n, k):
    return sum(comb(n, i) for i in range(min(n, k) + 1))


def check(n, supports, d):
    b = n - d
    N, B, D = 1 << n, 1 << b, 1 << d
    all_cols = columns(n)
    full, base = cutoffs(all_cols, n), cutoffs(columns(b), b)
    product = {l: [c for i, c in enumerate(all_cols)
                   if (i & (B-1)).bit_count() <= l]
               for l in range(-1, b + 1)}
    atoms = [comb(d, i) for i in range(d+1)]
    slice_mask = (1 << B) - 1
    layers = [[sum(slice_mask << (B*y) for y in range(D)
                   if (y ^ center).bit_count() == i)
               for i in range(d+1)] for center in range(D)]
    error = {(k, l): sum(atoms[i] * abs(size(b, k-i) - size(b, l))
                         for i in range(d+1))
             for k in range(-1, n+1) for l in range(-1, b+1)}
    counts = [0, 0, 0]
    for T in supports:
        masks = [(T >> (B*y)) & slice_mask for y in range(D)]
        r = {j: [rank(base[j], mask) for mask in masks] for j in base}
        def slice_r(j, y):
            return r[min(j, b)][y] if j >= 0 else 0
        C = {l: sum(slice_r(l, y) for y in range(D)) for l in product}
        for l in C:
            assert rank(product[l], T) == C[l]
        for k in range(-1, n+1):
            cols = full.get(k, [])
            total = rank(cols, T)
            for l in C:
                discrepancy = abs(total - C[l])
                assert discrepancy <= error[k, l]
                budget = sum(atoms[i] * abs(k-i-l) for i in range(d+1))
                assert (b+1)*error[k, l]**2 <= (B*budget)**2
                counts[0] += 1
            increases = [0]*(d+1)
            for u in range(D):
                earlier = prev = 0
                for i, layer in enumerate(layers[u]):
                    earlier |= layer
                    now = rank(cols, earlier & T)
                    diagonal = sum(slice_r(k-i, y) for y in range(D)
                                   if (y ^ u).bit_count() == i)
                    assert now - prev >= diagonal
                    increases[i] += now - prev
                    prev = now
                    counts[1] += 1
                assert prev == total
            for start in range(d+1):
                rhs = lhs = 0
                for end in range(start, d+1):
                    lhs += increases[end]
                    rhs += atoms[end] * C[min(b, max(-1, k-end))]
                    assert lhs >= rhs
                    counts[2] += 1
    return counts


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    random = Random(872026)
    totals = [0, 0, 0]
    for n in range(2, 8):
        if n <= 3:
            supports = range(1 << (1 << n))
        else:
            supports = [random.getrandbits(1 << n) for _ in range(12)]
        for d in range(1, n):
            part = check(n, supports, d)
            totals = [x+y for x, y in zip(totals, part)]
    print("product comparisons, layer increments, averaged bands", *totals)
