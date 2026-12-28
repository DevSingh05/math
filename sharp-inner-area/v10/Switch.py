"""Enclose the unique switch of Corollary 13.2 by testing two rational pairs.

See the supplementary argument in Transitions.md. The imported interval
class and arcsine use the same exact arithmetic as the Cheeger bounds.
"""
from bracket import Q, interval, arcsin, pi

if not __debug__:
    raise SystemExit("Run with assertions enabled.")


def check(radius, s_value, sign):
    R, s = interval(Q(radius)), interval(Q(s_value))
    half = interval(Q(1, 2))
    p = (R * R - half * half).root()
    r = (R * (R - p) / 2).root()
    d = (R * (R + p) / 2).root()
    X = (s * s - d * d).root() - r
    Y = (s * s - half * half).root() - p
    area = s * s * (pi - arcsin(half / s) - 2 * arcsin(d / s)) - Y / 2 - 2 * d * X
    G = X * X + Y * Y + 2 * r * X * Y / R - (2 * s - 1) * (2 * s - 1)
    W = area - pi * (1 - s) * (1 - s)
    assert (sign * G).lo > 0 and (-sign * W).lo > 0
    print("R", radius, "s", s_value, "G", G.bounds(20), "W", W.bounds(20))


if __name__ == "__main__":
    check(".56767042347278", ".76695423150224", 1)
    check(".56767042347280", ".76695423150241", -1)
