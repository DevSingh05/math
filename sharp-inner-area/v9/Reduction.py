"""Two candidate triangles through the equilateral transition.

Run with Python 3.10 or later, assertions enabled, beside Concavity.py,
Endpoint.py and Zones.py. The imports repeat the two original tests.
"""
from Zones import F, I, verify
import Concavity
import Endpoint

assert Concavity.F == Endpoint.F == F
unit = F // 100000


def point(n):
    return I(n * unit, n * unit)


lo = [56000 * unit, 75000 * unit, 0]
hi = [56636 * unit, 78000 * unit, 8600 * unit]
print("G_hh < 0", Concavity.recurse(lo, hi, 0))
print("G_lambda > 0", Endpoint.recurse(lo + [0], hi + [F // 5], 0))

root3 = point(300000).sqrt()
for i, upper in enumerate((56341, 56404, 56464, 56523, 56580, 56636)):
    top = 75500 + 500 * i
    s = point(top)
    transition = (s - point(25000)).sqrt() - (s - point(50000)) * root3.inv()
    assert transition.r < upper * unit
    for kind in (0, 1):
        verify(kind, 56000, upper, 100000 - top, 100500 - top)

x = point(47550)
for top, cutoff in ((77000, 56252), (78000, 56368)):
    s = point(top)
    q = s - point(50000)
    y = 2 * q * x
    P = (s * s - y * y).sqrt() + q * x * root3.inv() - q * (1 - x * x).sqrt()
    assert P.l > cutoff * unit
    print("s", top, "P >", cutoff, "in units of 1/100000")
