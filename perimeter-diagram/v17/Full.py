"""Rational checks on the rectangle about the full model."""

from fractions import Fraction as F
from math import factorial as fact


def sine(x):
    return sum(F((-1) ** n, fact(2 * n + 1)) * x ** (2 * n + 1) for n in range(8))


def sin_hi(x):
    return sine(x) + x**17 / fact(17)


def cos_hi(x):
    return sum(F((-1) ** n, fact(2 * n)) * x ** (2 * n) for n in range(9))


def cosine(x):
    return cos_hi(x) - x**18 / fact(18)


def tan_lo(x):
    return sine(x) / cos_hi(x)


def slope_gt(x, k, y):
    return (1 - y) ** 2 * (1 - (k * sin_hi(x)) ** 2) > (k * cos_hi(x)) ** 2


def slope_lt(x, k, y):
    return (1 - y) ** 2 * (1 - (k * sine(x)) ** 2) < (k * cosine(x)) ** 2


L, H = F(".99081"), F(".99082")
pi, PI = F("3.14159"), F("3.14160")
assert L < F(".50461443") / (1 - F(".49070775"))
assert F(".50461444") / (1 - F(".49070776")) < H
assert (pi - F("1.21")) / 2 > F(".965")
assert (PI - F("1.19") + F(".02")) / 2 < F(".986")
assert L * sine(F(".955")) > sin_hi(F(".94"))
assert L * sine(F("1.21")) > sin_hi(F("1.186"))
assert pi / 2 - F(".024") > F("1.545")
assert 2 * F(".94") > PI / 2
assert 2 * tan_lo(F(".94") / 2) * sine(F("1.545")) > 1
assert 2 * tan_lo(F("1.545") / 4) * sine(F("1.545")) > F(".81")
assert slope_gt(F(".965"), H, F(".0275"))
assert slope_lt(F("1.21"), L, F(".0674"))
assert slope_gt(F(".955"), H, F(".0267"))
assert slope_lt(F(".986"), L, F(".0293"))
assert F(".0275") / F(".0674") > F(".408")
assert F(".0267") / F(".0293") > F(".91")
assert 2 * (1 - F(".408")) / (1 - F(".408") / 2) < F("1.49")
assert 2 * (1 - F(".91")) == F(".18")
assert F(".2") + 2 * F(".8") * F(".81") == F("1.496")
print("Full rectangle verified")
