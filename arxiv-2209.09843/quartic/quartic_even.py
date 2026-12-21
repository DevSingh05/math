"""The finite interval checks in QuarticEven.md. Python standard library only."""

from fractions import Fraction
from itertools import product


def possible_intervals(s, T, U, t, m2, L, gamma, steps=128):
    """Necessary intervals for a. Absence of an interval excludes the tuple."""
    z = s * t + m2
    if not z or z % gamma:
        return
    norm = -z * z // gamma
    M = 4 * s**3 - 3 * T * s**2 + 2 * L * s - (4 * t - U) * norm // z
    N = norm - s**4 + T * s**3 - L * s * s + M * s
    if not N or not 1 - T + L - M + N:
        return
    if N > max(0, M) + T + max(0, -L) or N < min(0, M) - 1 - max(0, L):
        return
    for k in range(steps):
        lo, hi = Fraction(k, steps), Fraction(k + 1, steps)
        if (
            N
            + lo**4
            - T * hi**3
            + L * (lo if L > 0 else hi) ** 2
            - M * (hi if M > 0 else lo)
            > 0
        ):
            continue
        if (
            N
            + hi**4
            - T * lo**3
            + L * (hi if L > 0 else lo) ** 2
            - M * (lo if M > 0 else hi)
            < 0
        ):
            continue
        yield lo, hi


def first_split():
    count = 0
    for T in (1, 2):
        for U, s, L in product((1 - T, 2 - T), (2, 3), range(T - 1, T + 2)):
            for t in range(-6, s):
                for m1 in range(max(t, 0), s):
                    m2 = m1 - t
                    for gamma in (-3, -2, -1, 1, 2, 3):
                        if s > T + 1 or s > T and gamma != -1:
                            continue
                        for lo, hi in possible_intervals(s, T, U, t, m2, L, gamma):
                            count += 1
                            low_c = (m1 * lo + m2 * (1 - hi)) / (s - lo)
                            assert low_c >= hi or (
                                2 * s - 1 - 2 * m1
                            ) * low_c >= 1 - lo * (1 - hi)
    print("first split, candidate intervals excluded", count)


def minus_two():
    count = 0
    for s, T, U, t in product(range(-3, 9), (1, 2), (-1, 0, 1), range(-15, 16)):
        if T + U not in (1, 2):
            continue
        for m2 in range(abs(s) + abs(t) + 1):
            m1 = t + m2
            if m1 < -1 or min(m1, m2) >= max(abs(s), abs(1 - s)):
                continue
            for E, G in product(range(3), range(2)):
                if E + 2 * m1 < 0 or G + 2 * m2 < 0:
                    continue
                hmax = max(E, (2 * E + 1 + 2 * G + 1 - T + s + m1 + 3 * m2) // 2)
                for H in range(hmax + 1):
                    for Q in (1, 2) if E or H else (0, 1, 2):
                        L = Q - E * T - H * U + T - 1
                        if (
                            abs(2 * (L + 3 * s * s - 2 * T * s) + 3 * t * t - U * t)
                            > 2 * (1 + abs(T - 2 * s)) + 2 * abs(t) + 2
                        ):
                            continue
                        for lo, hi in possible_intervals(s, T, U, t, m2, L, -2):
                            count += 1
                            # m1*a+m2*(1-a) = (a-s)*v
                            lhs = sorted(
                                (m1 * lo + m2 * (1 - lo), m1 * hi + m2 * (1 - hi))
                            )
                            for vmin, vmax in ((0, 1 - lo), (-hi, 0)):
                                if vmin < 0 and H > E:
                                    continue
                                right = [
                                    (x - s) * v for x in (lo, hi) for v in (vmin, vmax)
                                ]
                                assert lhs[0] >= max(right) or lhs[1] <= min(right), (
                                    s,
                                    T,
                                    U,
                                    t,
                                    m2,
                                    H,
                                    lo,
                                    hi,
                                )
    print("minus two, candidate intervals excluded", count)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    first_split()
    minus_two()
