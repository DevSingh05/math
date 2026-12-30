"""Rational bounds for the early interval in Section 48."""
from fractions import Fraction as F


def require(condition, description):
    if not condition:
        raise ArithmeticError(description)


def exp_bounds(x):
    """Taylor bracket at rational x via the first omitted term and a geometric tail."""
    x = F(x)
    if x < 0:
        a, b = exp_bounds(-x)
        return 1/b, 1/a
    require(x < 40, 'Taylor range')
    term = result = F(1)
    for j in range(1, 151):
        term *= x/j
        result += term
    return result, result + term*x/151/(1-x/152)


t = F('1e-8')
u = F('1e-4')
k = 5_500_000_000
c = F('1.249')
# Archimedean bounds 223/71 < pi < 22/7.
require(2*F(223, 71)*F('.4')**2 > 1, 'normal density upper bound')
require((1-u*u/2)**2 > 2*F(22, 7)*F('.398')**2, 'normal density lower bound')
require(F('.08')*exp_bounds(-9)[1] < F('.00001'), 'root bias')
require(F('.398')*u > F('.00001'), 'length lower bound')
require(exp_bounds((4+u)*u + (4+u)**2/2)[1] < 3000, 'history distortion')
require(3000*t < F('.398')*u, 'length upper bound')
require(exp_bounds(-8+2*u*u)[1] < F('.000336'), 'early support fraction per unit mass')
require(F('.4')*c < F('.49999'), 'positive low-side margin')
require(F('.4')*exp_bounds(-8)[1]/2 < F('.0000671'), 'upper bound on twice the Gaussian tail')
require(exp_bounds('.7')[0] > 2, 'logarithm upper bound')
require(F('.005')**2/(2*F('.25')*F('.75')*F('.7')) > F('.0000671'), 'p > .245')
# H2(2^-k) <= (k+2) 2^-k. The polynomial prefactor times 2^-k decreases.
require(c*102*F(1, 2**100) < u and k >= 100, 'shift size')
require(exp_bounds(8*u)[1] < F('1.001'), 'intensity inflation')
require(exp_bounds(-8*(4+u))[0] > F('1.265e-14'), 'reward minimum')
price = F('.245')*F('.999')*8*c*k*F('1.265e-14')
gain = t*(price-F('.000168'))/32
require(gain > F('6e-16'), 'price after support cost and widths')
print('Early price above', price)
print('Strict decrease exceeds', gain, 'times epsilon')
