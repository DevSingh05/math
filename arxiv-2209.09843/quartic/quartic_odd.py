"""Exact residual arithmetic of QuarticOdd.md. Python standard library only."""

from fractions import Fraction
from itertools import product


def options():
    # Return t,r,A,B,C,e,Q from QuarticOdd.md.
    for t in (1, 3, 5, 7):
        for r in (1, 3):
            if r > t:
                continue
            beta = 1 + r - t
            R = -(beta - 2) * (beta + 2 * t) - 4
            for C, e, Q in product(range(1, t + 1), (0, 1), (1, 2)):
                for q in range(-abs(R), 0):
                    if R % q:
                        continue
                    u = 1 - 4 * e - 4 * C + 2 * beta - q
                    if u % 4 == 0 and u // 4 >= C:
                        yield t, r, 0, u // 4, C, e, Q

    for r in (1, 3):
        beta = r
        R = -beta * beta
        for A, C, e, Q in product(range(36), range(1, 36), (0, 1), (1, 2)):
            if A + C > 35:
                continue
            for q in range(-abs(R), abs(R) + 1):
                if not q or R % q:
                    continue
                u = 1 - 4 * e + 8 * A - 4 * C + 2 * beta - q
                if u % 4 == 0 and u >= 0:
                    yield 1, r, A, u // 4, C, e, Q

    for t in range(3, 200, 2):
        for j in range(t + 1):
            r = 2 * t + 2 * j - 1
            beta = 1 + r - t
            w = beta + 2 * t
            R = -(beta - 2) * w - 4
            for q in (3, 7, 11, 15):
                if R % q:
                    continue
                offset = 3 * beta**2 * q - 3 * w**2 + 2 * w
                for L in range(
                    (-221 - offset) // (4 * q), 1 + (221 - offset) // (4 * q)
                ):
                    for e, Q in product((0, 1), (1, 2)):
                        C = Q - L
                        u = 1 - 4 * e - 4 * C + 2 * beta - q
                        if u % 4 == 0 and u >= 0 and C >= 1:
                            yield t, r, 0, u // 4, C, e, Q


def candidates():
    for t, r, A, B, C, e, Q in options():
        if A and B:
            continue
        beta = 1 + r - t
        w = beta + 2 * t
        R = -(beta - 2) * w - 4
        q = 1 - 4 * e + 8 * A - 4 * B - 4 * C + 2 * beta
        assert R and q and R % q == 0 and q % 4 == 3
        L = Q - A - C
        M8 = 4 * beta**3 - 6 * beta**2 + 8 * L * beta + (4 * w - 2) * (R // q)
        if M8 % 8:
            continue
        M = M8 // 8
        N16 = R * (R // q) - beta**4 + 2 * beta**3 - 4 * L * beta**2 + M8 * beta
        if N16 % 16:
            continue
        N = N16 // 16
        if N and L - M + N:
            yield t, r, A, B, C, L, M, N


def exclude(row, lo=Fraction(0), hi=Fraction(1), depth=20):
    """Certify no possible root in [lo,hi] by enclosing the quartic and shares."""
    t, r, A, B, C, L, M, N = row
    if (
        lo**4 - hi**3 + L * (lo if L > 0 else hi) ** 2 - M * (hi if M > 0 else lo) + N
        > 0
    ):
        return
    if (
        hi**4 - lo**3 + L * (hi if L > 0 else lo) ** 2 - M * (lo if M > 0 else hi) + N
        < 0
    ):
        return
    if A * lo + min(B, C) * (1 - hi) + lo * (1 - hi) >= 1:
        return
    beta = 1 + r - t
    den = (beta - 2 * hi, beta - 2 * lo)
    if den[0] * den[1] > 0:
        num = (lo**2 - (t - 1) * (1 - lo), hi**2 - (t - 1) * (1 - hi))
        vals = [n / d for n, d in product(num, den)]
        zl = max(0, min(vals))
        zh = min(1 - lo, max(vals))
        if zh <= zl:
            return
        yl = max(0, 1 - hi - zh)
        if A * lo + B * yl + C * zl + lo * (1 - hi) >= 1:
            return
    assert depth > 0, (row, lo, hi)
    mid = (lo + hi) / 2
    exclude(row, lo, mid, depth - 1)
    exclude(row, mid, hi, depth - 1)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    rows = list(candidates())
    print("integral candidates including any duplicates", len(rows))
    for row in rows:
        exclude(row)
    print("all intervals excluded")
