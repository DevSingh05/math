"""Integer checks for Early.md. No prime searches or label cutoffs."""

from fractions import Fraction as Q
from itertools import product


def cubic(x, T, L, N):
    return x**3 - T * x**2 + L * x - N


def check():
    candidates = []
    for T, q, (i, j) in product((1, 2), (1, 2), ((2, 0), (0, 1))):
        const = 5 - 4 * i - 4 * j
        for d in range(1, abs(const) ** 3 + 1):
            if const**3 % d:
                continue
            L = Q((8 * q - 2 * T - 9 - 12 * (i - j)) * d, const * 4) + Q(4 * T - 3, 4)
            N = (1 - 2 * T + 4 * L - d) / 8
            if L.denominator != 1 or N.denominator != 1 or not 1 <= N <= L - T:
                continue
            candidates.append((T, int(L), int(N), q, d, i, j))
            if i == 2:
                # a>2/5, b(1+a²)-2a is decreasing and already negative at 2/5.
                assert cubic(Q(2, 5), T, L, N) < 0
                assert (1 - Q(2, 5)) * (1 + Q(2, 5) ** 2) < 2 * Q(2, 5)
            else:
                # v>0 requires b>a(1+b²), or 1-3a+2a²-a³>0.
                # The cubic for the candidate at a implies
                # 1-3a+2a²-a³=(2-T)a²+(L-3)a+1-N.
                assert T == 2 and L >= 3 and 2 * (1 - N) + L - 3 <= 0
    assert len(candidates) == 9
    return candidates


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    print(*check(), sep="\n")
