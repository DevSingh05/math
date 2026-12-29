"""Small exact checks for the dimension and slice lemmas."""

from collections import Counter
from fractions import Fraction
from math import comb
from random import Random


def rank(words):
    pivots = {}
    for word in words:
        while word:
            pivot = word.bit_length() - 1
            if pivot not in pivots:
                pivots[pivot] = word
                break
            word ^= pivots[pivot]
    return len(pivots)


def monomials(weights):
    size = 1 << len(weights)
    deg = [sum(k for i, k in enumerate(weights) if I >> i & 1) for I in range(size)]
    words = [sum(1 << x for x in range(size) if x & I == I) for I in range(size)]
    return deg, words


def supported(words, E):
    return len(words) - rank(f & ~E for f in words)


def choose(words, bits):
    f = 0
    for j, word in enumerate(words):
        if bits >> j & 1:
            f ^= word
    return f


def local_check(t):
    deg, mon = monomials((1,) * t)
    for a in range(t + 1):
        for b in range(a, t + 1):
            window = [f for i, f in zip(deg, mon) if a <= i <= b]
            tail = [x for x, i in enumerate(deg) if i >= a]
            beta = sum(Fraction(comb(t, j), sum(comb(t, k) for k in range(j + 1)))
                       for j in range(t - b, t - a + 1))
            total = 0
            for bits in range(1 << len(tail)):
                E = sum(1 << x for i, x in enumerate(tail) if bits >> i & 1)
                dim = supported(window, E)
                assert dim <= beta * E.bit_count()
                total += dim
            p = Fraction(total, len(window) << len(tail))
            assert p ** beta.numerator * 2 ** beta.denominator <= 1
    print(f"All windows and all erasures on {t} variables passed")


def main_check(weights, t, e, g, exhaustive):
    assert weights[:t] == (1,) * t
    assert e - 1 >= t + sum(x for x in weights if x > 1)
    rng = Random(100 + len(weights))
    deg, mon = monomials(weights)
    udeg, umon = monomials(weights[:t])
    odeg, _ = monomials(weights[t:])
    W = sum(weights)
    q = W - e - g
    assert q >= 0
    lo, hi = e - 1, W - g + q + 1
    small = [f for i, f in zip(deg, mon) if i == lo]
    big = [f for i, f in zip(deg, mon) if i == e]
    broad = [f for i, f in zip(deg, mon) if i <= hi]
    levels = [[f for i, f in zip(deg, mon) if i <= j] for j in range(W + 1)]
    x = choose(big, rng.randrange(1, 1 << len(big)))
    inner = [[f for i, f in zip(udeg, umon) if lo <= d + i <= hi] for d in odeg]
    laws = [Counter() for _ in odeg]
    samples = (range(1 << len(small)) if exhaustive else
               [rng.getrandbits(len(small)) for _ in range(25)])
    for bits in samples:
        E = x ^ choose(small, bits)
        dim = supported(broad, E)
        R = [rank(f & E for f in row) for row in levels]
        for j in range(1, W):
            assert R[j] - R[j - 1] == (supported(levels[W-j], E)
                                       - supported(levels[W-j-1], E))
        assert R[g] - (R[g-q-2] if g>=q+2 else 0) <= dim
        bound = 0
        for I, d in enumerate(odeg):
            slice_E = E >> (I << t) & ((1 << (1 << t)) - 1)
            assert all(d + i >= lo or not (slice_E >> j & 1)
                       for j, i in enumerate(udeg))
            bound += supported(inner[I], slice_E)
            laws[I][slice_E] += 1
        assert dim <= bound
    if exhaustive:
        for d, law in zip(odeg, laws):
            assert len(law) == 1 << sum(d + i >= lo for i in udeg)
            assert len(set(law.values())) == 1
    else:
        for I, d in enumerate(odeg):
            assert rank(f >> (I << t) & ((1 << (1 << t)) - 1)
                        for f in small) == sum(d + i >= lo for i in udeg)
    print(f"{weights=} {t=} {e=} {g=} {q=} {len(samples)=} {exhaustive=} passed")


if __name__ == "__main__":
    for t in range(1, 5):
        local_check(t)
    main_check((1,) * 5, 1, 2, 2, True)
    main_check((1,) * 5, 2, 3, 2, True)
    main_check((1,) * 7, 2, 3, 3, False)
    main_check((1,) * 8, 2, 3, 3, False)
    main_check((1,) * 8 + (2,), 2, 5, 4, False)
    main_check((1,) * 9 + (2,), 2, 5, 5, False)
