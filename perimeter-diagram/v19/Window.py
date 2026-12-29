"""Rational bounds to reuse the first full-model rectangle comparison."""

from fractions import Fraction as F
from math import factorial


def sine(a):
    return sum((-1) ** n * a ** (2 * n + 1) / factorial(2 * n + 1) for n in range(8))


def sin_hi(a):
    return sine(a) + a**17 / factorial(17)


def cos_hi(a):
    return sum((-1) ** n * a ** (2 * n) / factorial(2 * n) for n in range(9))


def cosine(a):
    return cos_hi(a) - a**18 / factorial(18)


def check():
    k, K = F(".99642"), F(".99643")
    assert k < F(".50172709") / (1 - F(".49647198"))
    assert F(".50172710") / (1 - F(".49647199")) < K
    assert F("1.175") < F("1.18544") < F("1.18545") < F("1.195")
    assert (F("3.14159") - F("1.195")) / 2 > F(".973")
    assert (F("3.14160") - F("1.175") + F(".02")) / 2 < F(".994")
    assert F(".973") - F(".01") == F(".963")
    assert k * sine(F(".963")) > sin_hi(F(".94"))
    assert k * sine(F("1.195")) > sin_hi(F("1.171"))
    assert F("3.14159") / 2 - F(".024") > F("1.545")

    for x, y in [(".973", ".0111"), (".963", ".0108")]:
        a, b = F(x), F(y)
        assert (1 - b) ** 2 * (1 - (K * sin_hi(a)) ** 2) > (K * cos_hi(a)) ** 2
    for x, y in [("1.195", ".0258"), (".994", ".0119")]:
        a, b = F(x), F(y)
        assert (1 - b) ** 2 * (1 - (k * sine(a)) ** 2) < (k * cosine(a)) ** 2
    assert F(".0111") / F(".0258") > F(".43")
    assert F(".0108") / F(".0119") > F(".907")
    assert 2 * (1 - F(".43")) / (1 - F(".43") / 2) < F("1.46")
    assert 2 * (1 - F(".907")) < F(".19")
    print("Full model on the second rectangle verified.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    check()
