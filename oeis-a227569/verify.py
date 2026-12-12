"""Exact interval certificate for complementary Engel sums. Standard library only."""
from math import isqrt

START = 1000
SCALE = 10**523
GRID = 10**1100
# A residual in these units stands for (target - partial sum) * GRID.
RADIUS = GRID // SCALE
MIN_DEPTH = 10**20


def early_prefixes():
    # Fix 1 and 2 on side A. R = AB(2 - partial sum).
    # A word records the membership of side A by a bit mask.
    states = [(1, 1, 1, 0)]
    for n in range(2, START + 1):
        children = []
        for r, a, b, word in states:
            alternatives = [(n*r-b, n*a, b, word | (1 << n))]
            if n > 2:
                alternatives.append((n*r-a, a, n*b, word))
            for residue, left, right, mask in alternatives:
                # The closed interval of possible tails meets the target interval.
                err = left*right
                if residue*SCALE + err < 0:
                    continue
                if n*(residue*SCALE - err) > (left+right)*SCALE:
                    continue
                children.append((residue, left, right, mask))
        states = children
    assert len(states) == 6
    assert len({s[3] for s in states}) == 6
    assert sum(bool(word & (1 << 3)) for _, _, _, word in states) == 4
    return states


def follow(r, a, b, word):
    p, q = sorted((a,b))
    # Charge ALL future additions on the larger-product side just once.
    # Thus the residual now refers only to the remaining sparse terms.
    dense_allowance = (GRID + START*q - 1)//(START*q)
    lo = (r*GRID)//(p*q) - RADIUS - dense_allowance
    hi = (r*GRID)//(p*q) + RADIUS + 1
    n = START
    sparse = [i for i in range(2, START+1) if bool(word & (1<<i)) == (p == a)]
    while True:
        assert lo > 0
        # The smallest possible next sparse digit exceeds this cutoff.
        cutoff = (GRID-1)//(p*(hi + dense_allowance))
        if cutoff > MIN_DEPTH and p*cutoff**2 >= 10**6*SCALE:
            assert cutoff >= n
            n = cutoff
            break
        j = GRID//(p*hi) + 1
        # Strictly between 1/j and 1/(j-1) after rescaling by p.
        assert p*j*lo > GRID
        assert p*(j-1)*hi < GRID
        assert j > n
        # The next sparse digit is forced for every representation.
        p *= j
        lo -= (GRID+p-1)//p
        hi -= GRID//p
        n = j
        sparse.append(j)
    # For the actual finite partial sum at n add back the unused dense
    # tail allowance. This encloses the whole target interval in I_n.
    assert n*p*(hi + dense_allowance) < GRID
    assert p < q
    # Gap plus overlap lengths are bounded by 2/(p*n^2)+6/(n*sqrt(p*q)).
    # The present q is only the initial dense product, a lower bound.
    # Bound the relative loss using integer ceilings in units of 10^-15.
    units = 10**15
    def upper(denominator):
        return (units*SCALE + denominator-1)//denominator
    cost = upper(p*n*n) + upper(n*isqrt(p*q)) * 3
    print(f"prefix {sparse[:3]}, forced through {n}, bound {cost} x 10^-15")
    return cost


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    costs = [follow(*entry) for entry in early_prefixes()]
    print("Combined relative exceptional measure at most", sum(costs), "x 10^-15")
    assert sum(costs) <= 31


if __name__ == '__main__':
    main()
