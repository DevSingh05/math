"""Finite checks for conditioning on random affine flats."""
from fractions import Fraction as Q


def certify(ok, name):
    if not ok:
        raise ArithmeticError(name)


def rank(forms):
    pivots = {}
    for f in forms:
        while f:
            i = f.bit_length()
            if i not in pivots:
                pivots[i] = f
                break
            f ^= pivots[i]
    return len(pivots)


def subsets(F):
    B = F
    while True:
        yield B
        if B == 0:
            break
        B = (B-1) & F


# On the three-cube, ask for a prior linear observation and two linear
# observations per site of a uniform binary vector. All entropies are ranks.
points = list(range(8))
planes = [sum(1 << i for i in points if (a & i).bit_count() % 2 == h)
          for a in range(1, 8) for h in range(2)]
tests = 0
for seed in range(1, 10):
    rows = [[(1 << i) | (seed << 8), ((47*i+seed*69)*seed) % 1024] for i in points]
    prior = [35*seed, 1023]
    rks = [rank(prior + [f for i in points if M >> i & 1 for f in rows[i]]) for M in range(256)]
    # Old and fresh masks both have retention probability 1/2.
    # h is entropy conditional on the old mask and its revealed variables.
    h = [Q(sum(rks[S | M]-rks[S] for S in range(256)), 256) for M in range(256)]
    # The union has retention probability 3/4.
    new = [Q(sum(3**S.bit_count()*(rks[S | (1 << i)]-rks[S]) for S in range(256)), 4**8) for i in points]
    for F in planes:
        pairs = [B for B in subsets(F) if B.bit_count() == 2]
        gap = sum(h[B]+h[F ^ B]-h[F] for B in pairs)/6
        area = sum(h[B] for B in subsets(F))/16
        deriv = sum((2*B.bit_count()-4)*h[B] for B in subsets(F))/8
        target = sum(new[i] for i in points if F >> i & 1)
        certify(target <= deriv <= 2*area, 'dropping observations and derivative')
        certify(0 <= 2*area-h[F] <= 64*gap, 'plane sampling comparison')
        tests += 1
print(tests, 'exact conditional mask and derivative tests passed.')
