"""Check the final coefficient obstruction in README.md with Python 3.

The bounds are uniform. From E[n+r]-E[n], each Z difference costs at most
two and the difference of the last bits at most one. Thus
(k-1+g)|f| <= 5, giving 4 <= k <= 6 and |f|=1.
"""
from itertools import product

BIT = (0, 1)
Z = (-1, 0, 1)


def first_three():
    """Use (3)-(7), retaining the possible long-gap equality."""
    long = set()
    short = set()
    for k, f, g, I, C, q in product(range(4, 7), (-1, 1), BIT, BIT, BIT, BIT):
        D = k*(k-1)//2+C-I+k*g
        # q=1-J[n-s]. In the long case V=W=0.
        for z, d, h, u, v, p in product(Z, Z, BIT, (-1, 0), Z, BIT):
            R = z+d+q-h+u+v+p
            if (k != 4 or d >= 0) and D*f == R:
                long.add((k, f, z, d, q, v))
            if k != 4 or d == 0:
                assert abs(R) < D
                short.add((k, f, g, I, C, q, R, D))
    assert long == {(4, 1, 1, 1, 1, 1)}
    return short


def short_case(rows):
    """If V and W differ then (5) uniquely determines B1."""
    for k, f, g, I, C, q, R, D in rows:
        for V, W in ((1, 0), (0, 1)):
            B1 = (R-D*f)*(V-W)
            if V:
                # The comparison at m+r forces a large delta.
                if C != 1 or I or g:
                    continue
                H = k*B1+(k-1)*f
                assert not -3-q <= H <= 5-q
            else:
                for o, l in product(BIT, repeat=2):
                    j, w = l, 1-g+o
                    if w not in BIT:
                        continue
                    et = B1+f*(1-j+(k-1)*l)
                    etr = -(k-1+o)*B1+f*(2-k-w+(k-1)*j-k*(k-1)//2*l+(k-1)*W)
                    H = (k+o)*B1+(1-g+o+(k-2)*(k+1)//2*l)*f
                    assert H == et-etr
                    assert not -3-q <= H <= 5-q


def long_case():
    for a, b, c in product(BIT, repeat=3):
        if a+b <= 1 and b+c <= 1 and a-b+c == 0:
            assert (a,b,c) == (0,0,0)
    for z, j, i, delta, contribution in product(Z, BIT, BIT, Z, BIT):
        if z-1-j == 0 and delta+contribution >= 0:
            assert 1+z+delta+contribution-i > 0


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use Python without -O")
    rows = first_three()
    short_case(rows)
    long_case()
    print(len(rows), "short-case parameter rows checked. Unique long-case equality excluded.")
