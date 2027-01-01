"""Exact finite checks for the constructions in Atoms.tex.

All inputs are finite. The depth, trial alphabet and approximation cutoffs
below are part of the checks, not estimates for a gravitational trajectory.
"""
from fractions import Fraction as Q
from itertools import product
from collections import Counter


def mask(depth, prefix, total):
    width = total >> depth
    return ((1 << width) - 1) << (prefix * width)


def allocate():
    # Eight equal cells. Three stages, arbitrary inputs of length j,
    # and integral requests with total at most four cells.
    n = 8
    tested = 0
    for sizes in product(range(5), repeat=3):
        if sum(sizes) > 4:
            continue
        for guesses in product(range(1), range(2), range(4)):
            used = 0
            for j, (a, request) in enumerate(zip(guesses, sizes)):
                for depth in range(j, -1, -1):
                    cell = mask(depth, a >> (j-depth), n)
                    if (2*request <= cell.bit_count() and
                            2*(cell & used).bit_count() <= cell.bit_count()):
                        break
                else:
                    raise AssertionError("No eligible prefix")
                fresh = cell & ~used
                take = 0
                for _ in range(request):
                    bit = fresh & -fresh
                    assert bit and not bit & used
                    take |= bit
                    fresh ^= bit
                assert take.bit_count() == request and take & ~cell == 0
                used |= take
            bad = 0
            for depth in range(4):
                for word in range(2**depth):
                    cell = mask(depth, word, n)
                    if 2*(cell & used).bit_count() > cell.bit_count():
                        bad |= cell
            assert used.bit_count() == sum(sizes)
            assert bad.bit_count() <= 2*sum(sizes)
            tested += 1
    return tested


def crossing():
    # Four increments divided between two words. A rational point strictly
    # beyond the final increment models a possible unobserved remainder.
    tested = 0
    for steps in product(range(3), repeat=4):
        alpha = Q(sum(steps)) + Q(1, 3)
        for shares in product(*(range(x+1) for x in steps)):
            for q in (Q(1, 2), Q(1, 4)):
                lengths = 0
                for ds in (shares, [u-v for u, v in zip(steps, shares)]):
                    r = end = 0
                    hits = 0
                    for a, b in zip(steps, ds):
                        start = max(r, end)
                        end = start + b/q
                        lengths += end - start
                        hits += start < alpha < end
                        r += a
                    assert hits <= 1
                    if any(sum(ds[s:]) > q*(alpha-sum(steps[:s])) for s in range(4)):
                        assert hits == 1
                assert lengths == sum(steps)/q
                tested += 1
    return tested


def route(bits):
    # First three positions are control, frozen and free. The remaining
    # roles adapt to the previous control and frozen digits.
    f = []
    for i, bit in enumerate(bits):
        if i % 5 == 0:
            c = bit
        elif i % 5 == 1 or (i % 5 > 2 and (c ^ f[-1])):
            f.append(bit)
    return tuple(f)


def routing():
    # Prefix counts under all fair inputs vs the predicted frozen-subword
    # probability. A finite dyadic cutoff replaces the random benchmark.
    depth = 12
    frozen_length = 3
    count = Counter()
    words = list(product((0, 1), repeat=depth))
    for bits in words:
        f = route(bits)
        assert len(f) >= frozen_length
        val = sum(v << (frozen_length-1-i) for i, v in enumerate(f[:frozen_length]))
        if val < 5:
            count.update(bits[:l] for l in range(depth+1))
    checked = 0
    for n in range(depth+1):
        for tau in product((0, 1), repeat=n):
            f = route(tau)
            left = sum(Q(v, 2**(i+1)) for i, v in enumerate(f))
            overlap = max(0, min(Q(5, 8), left + Q(1, 2**len(f))) - left)
            assert Q(count[tau], 2**depth) == overlap / (2**(n-len(f)))
            checked += 1
    return checked


def discrepancy():
    cases = 0
    for p in range(33):
        for n in range(1025):
            count = min(1, n) + (n >= 3) + p*max(0, n-3)//32
            assert abs(32*count - p*n) <= 64
            cases += 1
    return cases


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    for test in (allocate, crossing, routing, discrepancy):
        print(test.__name__, test())
