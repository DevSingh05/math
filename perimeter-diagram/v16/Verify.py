"""Rational sign tests for the analytic and uniform dual comparisons."""

from fractions import Fraction as F
from math import factorial


def sine(z):
    z = F(z)
    return sum((-1) ** j * z ** (2 * j + 1) / factorial(2 * j + 1) for j in range(6))


def sin_hi(z):
    return sine(z) + F(z) ** 13 / factorial(13)


def cos_hi(z):
    z = F(z)
    return sum((-1) ** j * z ** (2 * j) / factorial(2 * j) for j in range(7))


def cosine(z):
    return cos_hi(z) - F(z) ** 14 / factorial(14)


def tan_lo(z):
    return sine(z) / cos_hi(z)


def tan_hi(z):
    return sin_hi(z) / cosine(z)


x = F(".086")
y = 1 - x
A = F(".996")
assert F(".45297") > F(".5") - x * (1 - F(".45297"))
assert A * A < 1 - x * x
assert 1 - y * y < (F(1, 3) + x * y) ** 2
assert F(".94") ** 2 < 1 - F(1, 9)
assert F(1, 3) < sine(".34")
assert x < cosine("1.48")
assert sine(".8") * (1 + cosine(".8")) > 1
assert (
    F(2) * A / ((1 + x) * (1 + F(1, 3))) - F(1, 3) / (2 * F(".94") ** 2) - 12 * x / y
    > 0
)
print("All-depth positivity of the tilt curvature verified.")

assert F(".081") < F(".04") * (1 / tan_hi(".86") + 1 / tan_hi(".70"))
assert F(".097") > F(".04") * (1 / tan_lo(".78") + 1 / tan_lo(".62"))
assert F(".062") < F(".04") / sin_hi(".70")
assert F(".069") > F(".04") / sine(".62")
assert F(".41") < tan_lo(".39")
assert tan_lo(".7275") + tan_lo(".12") > 1
assert sine("1.455") > F(".99")
assert tan_hi(".43") + tan_hi(".35") + F(".04") + F(".069") < F(".94")
assert sine(".05") > F(".049")
assert (F(".081") + F(".062")) * F(".99") * F(".049") > F(".006")
assert 2 * tan_hi(".8925") + F(".122") < 3
assert F(".0022") / 5 - F(".006") + 3 * tan_hi(".0011") < 0
print("Positive paired transfers, right-cone signs and strict tilt loss verified.")
