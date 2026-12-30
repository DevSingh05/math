"""Finite tests for the two ordinary rank comparisons. No external packages."""

from fractions import Fraction as Q
from functools import lru_cache
from itertools import combinations_with_replacement, product
from math import erfc, exp, pi, sqrt
from statistics import NormalDist


def subsets(mask):
    value = mask
    while True:
        yield value
        if value == 0:
            break
        value = (value - 1) & mask


def rank(n, k, support):
    basis = {}
    for m in range(1 << n):
        if m.bit_count() <= k:
            column = sum(1 << i for i in range(1 << n) if i & m == m)
            column &= support
            while column and column.bit_length() in basis:
                column ^= basis[column.bit_length()]
            if column:
                basis[column.bit_length()] = column
    return len(basis)


def profile():
    # Recover the simultaneous minimizing sets by sweeping all intersections
    # of the affine functions. Check feasibility and the tight level sets.
    checks = 0
    for n in (1, 2, 3):
        total = 1 << n
        cuts = sorted({Q(i, j) for j in range(1, total+1) for i in range(j+1)})
        for k in range(-1, n+1):
            ranks = [rank(n, k, a) for a in range(1 << total)]
            for mask in range(1, 1 << total):
                p = {}
                previous = 0
                for t in cuts:
                    costs = {a: ranks[a] + t*(mask ^ a).bit_count()
                             for a in subsets(mask)}
                    low = min(costs.values())
                    tight = 0
                    for a in costs:
                        if costs[a] == low:
                            tight |= a
                    assert tight & previous == previous and costs[tight] == low
                    for i in range(total):
                        if (tight ^ previous) >> i & 1:
                            p[i] = t
                    previous = tight
                    assert sum(p.values()) + t*(mask ^ tight).bit_count() == low
                    checks += 1
                assert sum(p.values()) == ranks[mask]
                for a in subsets(mask):
                    assert sum(p[i] for i in p if a >> i & 1) <= ranks[a]
    print("Profile caps:", checks)


def coordinate():
    # Equal-width steps aligned with the two selector thresholds.
    count = combined = 0
    for m in (2, 3, 4, 5):
        for k in range(1, m):
            b = Q(k, m)
            factor = 1 if 2*k <= m else 1 / (4*b*(1-b))
            for seq in combinations_with_replacement(range(5), 2*m):
                # Reversing input orientation leaves variance unchanged.
                # These numbers have range at most 4, so a_0 = 2.
                mean = Q(sum(seq), 2*m)
                y = (Q(sum(i*i for i in seq), 2*m) - mean**2)/4
                gamma = Q(sum(seq[-k:])-sum(seq[:k]), 4*k)
                assert 0 <= y <= 1 and 0 <= gamma <= 1
                assert 1-gamma <= factor*(1-y)
                count += 1
                for x, theta in product((Q(1, 20), Q(1, 2), Q(3, 4), Q(1)),
                                        (Q(0), Q(1, 3), Q(9, 10), Q(1))):
                    cost = 1-gamma + max(0, gamma-x+theta*(x-y/x)/2)
                    assert cost <= factor*(1-y)+1-theta
                    combined += 1
    print("Step laws:", count, "combined costs:", combined)


def phi(z):
    return exp(-z*z/2)/sqrt(2*pi)


@lru_cache(None)
def joint(p, v, c, w, k):
    """Independent Simpson integration of the conditional Gaussian CDF."""
    quantile = NormalDist().inv_cdf(p)
    slope = k / sqrt(c)
    scale = sqrt(w-slope*slope)
    steps = 1024
    delta = (quantile+10)/steps
    value = 0
    for j in range(steps+1):
        t = -10 + j*delta
        mult = 1 if j in (0, steps) else 4 if j % 2 else 2
        value += mult*phi(t)*erfc((slope*t-v)/(sqrt(2)*scale))/2
    return value*delta/3


def taylor():
    # Numerical diagnostic of the expansion, independent of the proof.
    count = 0
    worst = 0
    levels = (1., .6, .25, -.1, -.6, -.75, -.9, -1.)
    mean = sum(levels)/len(levels)
    h = [u-mean for u in levels]
    y = sum(u*u for u in h)/len(h)
    for p, v, a, m in product((.08, .5, .89), (-1.4, .1, 1.1),
                              (.25, .75), (1, 2, 3)):
        n = 2**24
        r = sqrt(m/4)
        u = [-1 if i < m else 1 if i >= 8-m else 0 for i in range(8)]
        gamma = -sum(l*t for l, t in zip(u, h))/(8*r*r)
        c = w = .16+a
        k = r*a
        d = .77
        q = NormalDist().inv_cdf(p)
        x = phi(q)/(sqrt(c)*d)
        s = sqrt(w-k*k/c)
        density = phi((v-q*k/sqrt(c))/s)/s
        prediction = r*d*density*(gamma-x+a*(x-y/x)/(2*c))
        actual = sum(joint(p+t*d/sqrt(n), v-l/(r*sqrt(n)), c-1/n,
                           w-1/n, k-r/n) for t, l in zip(h, u))/8
        error = abs(n*(actual-joint(p, v, c, w, k))-prediction)
        assert error < .0003
        worst = max(worst, error)
        count += 1
    print("Gaussian expansion tests:", count)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    profile()
    coordinate()
    taylor()
