"""Rational checks for the constants in the dilation argument.

The analytic estimates start at an equality point of Section 45.
There s > 3, 1/2 - p < .08 exp(-3s), kappa <= 1/2 - p,
E Y >= 4 exp(-2s) and the upper conditional mean is at most 12.
Here we verify all additional numerical comparisons by rationals.
"""

from fractions import Fraction as F
from math import factorial


def check(test, label):
    if not test:
        raise ArithmeticError(label)


def lower_exp(x):
    x = F(x)
    check(0 <= x, 'exponential argument')
    return sum(x**i/factorial(i) for i in range(28))


def upper_exp(x):
    x = F(x)
    check(0 <= x < 29, 'exponential tail')
    # After the first omitted term the successive ratios are <= x/29.
    return lower_exp(x) + x**28 / factorial(28) / (1-x/29)


s = F('3.9')
k = F('.08')
# Since pi < 4, sqrt(2*pi) < 3. Thus if the length were at most
# 3.9, then 1/2 - p >= Phi(0) - Phi(-.1) >= .1 exp(-.005)/3.
check(2*4 < 3**2 and 4-s == F('.1') and (4-s)**2/2 == F('.005'), 'normal bound')
check(k/lower_exp(9) < F('.1')/(3*upper_exp('.005')), 'length cutoff')
# For every larger length t, both exp(-t) and (t+5)*exp(-t)
# decrease. Integration by parts gives the integral of
# exp(-x^2/2) over x >= y at least y*exp(-y^2/2)/(y^2+1).
# For y=t+4 >= 1, y/(y^2+1) >= 1/(y+1). Restoring exp(-U)
# lowers the relative tail by at most a factor exp(-1/4).
check(s+4 >= 1 and s+5 > 1, 'relative Gaussian tail')
check(12*k/(4*lower_exp(s)) < F('.02'), 'tail mean cost')
check(8*k*(s+5)/(4*lower_exp(s-F(1,4))) < F('.04'), 'moving cutoff')
# The first coefficient in (45.1) lies between .2 and .25.
# The dilation lower bound uses E Y^2 <= 3 E Y checked below.
check(F('.2')-F('.02') > F('.1'), 'length derivative')
check(F('.2')-F('.04') > F('.25')/2, 'dilation derivative')
a = F(7,15)
# At x >= 3, .1*x <= x^2/30. For 1 <= x <= 2,
# x*(3-x)=2+(x-1)*(2-x) >= 2 and x^2/2 + 1/4 <= 2.25.
check((4-s)/3 <= F(1,2)-a and 2+F(1,4) == F('2.25'), 'second moment exponents')
# Integration by parts and integral_3^infty exp(-a*x^2) <= exp(-9a)/(6a).
check((3+1/(6*a))/(2*a*lower_exp(9*a)) < F('.06'), 'second moment tail')
check(2/upper_exp('2.25') > F('.06'), 'second moment central part')
check(8 / F(1,2) == 16, 'adjoint factor')
print('Rational checks passed for the moment and dilation bounds')
print('The dilation factor 1/2 gives the backward integral bound with factor 16')
