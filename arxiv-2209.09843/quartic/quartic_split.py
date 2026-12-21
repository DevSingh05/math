"""Exact arithmetic for QuarticSplit.md. Standard library only."""

from fractions import Fraction as Rat


def odd_split():
    count = 0
    for E, H in [(0, 0), (1, 0), (1, 1)]:
        I = -1 - 2 * E
        for digit in (0, 1):
            h = 8 * E + 4 * H - 3 - 4 * digit
            bound = abs(h * h - 4 * I * h + 16)
            assert bound > 0
            for q in range(-bound, bound + 1):
                if not q or (q - h) % 4 != 2:
                    continue
                B = (q - h) // 2
                z = B * B + 2 * I * B + 4
                if z % q:
                    continue
                assert z
                x = Rat(B, 2)
                norm = z * z // q
                for U in (1, 2):
                    for L in (
                        (0, 1, 2) if E == 0 else ((0, 1) if H == 0 else (1 - U, 2 - U))
                    ):
                        M = (
                            4 * x**3
                            - 3 * x**2
                            + 2 * L * x
                            + Rat((4 * (U - 1) - 2 - 8 * I - 4 * B) * norm, 8 * z)
                        )
                        N = Rat(norm, 16) - x**4 + x**3 - L * x * x + M * x
                        if (
                            M.denominator != 1
                            or N.denominator != 1
                            or not N
                            or not (L - M + N)
                        ):
                            continue
                        count += 1
                        assert N > 1 + max(0, M) + max(0, -L)
    print("odd split, integral candidates excluded", count)
    assert count == 7


def even_split():
    count = [0, 0]
    for E in (0, 1):
        for k in range(1, 3 + 2 * E):
            for t in list(range(k, k + 3)) + ([] if E else list(range(-k, 0))):
                for gamma in (1,) if not E or k > 2 else (-3, -2, -1, 1, 2, 3):
                    s = -k
                    z = t * s + max(-t, 0)
                    if z % gamma:
                        continue
                    norm = -z * z // gamma
                    for Q in (1, 2):
                        if t > 0 and not 1 <= Q + t - k - 1 <= 2:
                            continue
                        for H in range(1 + 2 * k - 2 * max(-t, 0), 201):
                            L = Q - E - H
                            M = (
                                4 * s**3
                                - 3 * s**2
                                + 2 * L * s
                                - (4 * t - 1) * norm // z
                            )
                            N = norm - s**4 + s**3 - L * s * s + M * s
                            if not N or not L - M + N:
                                continue
                            if t > 0:
                                bot, top = Rat(0), min(1, Rat(k + 1 - E, H * t))
                            else:
                                bot, top = max(0, 1 - Rat(k + 1, -H * t)), Rat(1)
                            # Enclose N - M*x + L*x^2 - x^3*(1-x).
                            lower = (
                                N
                                - M * (top if M > 0 else bot)
                                + L * (bot if L > 0 else top) ** 2
                                - top**3
                            )
                            upper = (
                                N
                                - M * (bot if M > 0 else top)
                                + L * (top if L > 0 else bot) ** 2
                            )
                            assert lower > 0 or upper < 0, (
                                E,
                                k,
                                t,
                                gamma,
                                Q,
                                H,
                                L,
                                M,
                                N,
                            )
                            count[t < 0] += 1
    print("even split, interval exclusions by sign", count)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    odd_split()
    even_split()
