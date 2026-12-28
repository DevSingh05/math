"""Direct signed-area tests at two depths. Use with TieBrackets.py."""
from TieBrackets import interval, bracket, half, equilateral, isosceles, two_units, root, sqrt3


def difference(t, R, second):
    q = half - t
    s = 1 - t
    x = bracket(lambda v: -isosceles(R, t, v), q/10, q/2)
    U = isosceles(R, t, x, True)
    if not second:
        assert (root(s*s-q*q)-q/sqrt3-R).l > 0
        z = bracket(lambda v: equilateral(R, t, v), '0', '.5')
        return U - equilateral(R, t, z, True)
    eta = bracket(lambda v: two_units(R, t, v), q*4/5, q*99/100)
    return two_units(R, t, eta, True) - U


if __name__ == '__main__':
    for depth, n, m in [
        ('.375', 535557482824789327726083, 541509427157976335571465),
        ('.45', 513248325643339575836305, 517923107069257469469000)
    ]:
        t = interval(depth)
        for second, lo in enumerate((n, m)):
            for i, sign in enumerate((-1, 1)):
                R = interval(lo+i)/10**24
                assert (1-t-R).l > 0 and (R-half).l > 0
                P = difference(t, R, second)
                assert (sign*P).l > 0
                print(depth, 'D-U' if second else 'U-E', lo+i, P.bounds(33))
