"""Exact check for the degree-four simultaneous case with l <= 1."""

from itertools import product
from collections import Counter


def options():
    # flags h,j,l,delta and sign
    for h, hh, l, de in product(range(2), repeat=4):
        if h + hh + l + de > 1:
            continue
        for sig in (-1, 1):
            if de and sig == 1 or (h + hh + l + de) == 0 and sig == -1:
                continue
            for T, q, e4, i, j, S in product(
                (1, 2), (1, 2), range(2), range(2), range(2), range(2)
            ):
                if j + S > 1:
                    continue
                C = 1 + 2 * h - S
                s = T - C
                b0 = j - i - (1 + h) * (1 - S)
                l0 = -b0 + s * C
                K = e4 - 2 * i - 3 * h * (1 - C) - C * (T - 1) + l0 - 1
                for w in range(-3, 4):
                    t = 2 * K - sig * de - w
                    gamma = t + K
                    if not gamma:
                        continue
                    B = 2 * t + b0
                    L = -B + s * C
                    U = q - h * T - L + T - 1
                    bound = max(abs(s), abs(1 - s)) * (abs(t) + 1)
                    for d in range(-bound, bound + 1):
                        if not d or abs(d * gamma) >= bound:
                            continue
                        z = d * gamma
                        D = z - s * t
                        M = 4 * s**3 - 3 * T * s**2 + 2 * L * s - (U - 4 * t) * d
                        N = -gamma * d * d - s**4 + T * s**3 - L * s * s + M * s
                        if N == 0 or 1 - T + L - M + N == 0:
                            continue
                        A = M + s * B - d * t
                        # Verify the norm and the constant coefficient of the quartic.
                        assert s**4 - T * s**3 + L * s * s - M * s + N == -gamma * d * d
                        assert s * A - d * D == N
                        val = 2 * s - 1 + S - d  # R+sig W
                        zero = 1 - S - j + 2 * D - A  # delta W
                        if not de and zero:
                            continue
                        if de:
                            Z = zero
                            R = val - sig * Z
                            candidates = [(R, Z)] if not R * Z else []
                        elif h:
                            candidates = [(r, (val - r) * sig) for r in range(i + 1)]
                        elif hh or l:
                            candidates = [
                                (val - sig * y, y) for y in range(hh * j + l * S + 1)
                            ]
                        else:
                            candidates = [(r, val - r) for r in range(val + 1)]
                        for R, Z in candidates:
                            if min(R, Z, i - h * R, j - hh * Z, S - l * Z) < 0:
                                continue
                            if (i - h * R) * (j - hh * Z):
                                continue
                            yield (
                                (T, L, M, N),
                                (h, hh, l, de, sig),
                                (s, t, z),
                                (i - h * R, j - hh * Z, R, S - l * Z, Z),
                            )


def scaled_value(poly, x, D):
    T, L, M, N = poly
    return x**4 - T * x**3 * D + L * x**2 * D**2 - M * x * D**3 + N * D**4


def grid_rejections(poly):
    T, L, M, N = poly
    # Integer root test, then four separate real roots by sign changes.
    if any(scaled_value(poly, x, 1) == 0 for x in range(-abs(N), abs(N) + 1)):
        return "integer root"
    signs = [scaled_value(poly, x, 8) > 0 for x in range(-256, 257)]
    if sum(a != b for a, b in zip(signs, signs[1:])) >= 4:
        return "totally real"
    return None


def reject(entry):
    poly, flags, (s, t, z), R = entry
    result = grid_rejections(poly)
    if result:
        return result
    T, L, M, N = poly
    h, hb, l, de, sig = flags
    D = 1 << 12
    for j in range(D):
        k = j + 1
        lo = (
            j**4
            - T * k**3 * D
            + min(L * j**2, L * k**2) * D**2
            - max(M * j, M * k) * D**3
            + N * D**4
        )
        hi = (
            k**4
            - T * j**3 * D
            + max(L * j**2, L * k**2) * D**2
            - min(M * j, M * k) * D**3
            + N * D**4
        )
        if lo > 0 or hi < 0:
            continue
        # On this interval a-s cannot vanish.
        assert (j - s * D) * (k - s * D) > 0
        from fractions import Fraction as F

        av = F(j, D), F(k, D)
        ends = [t + z / (x - s) for x in av]
        vl, vh = min(ends), max(ends)
        al, ah = av
        ul, uh = vl + h * al, vh + h * ah
        cl = 1 - ah * (1 - al) - uh
        ch = 1 - al * (1 - ah) - ul
        wl = min(sig * vl, sig * vh) + de + hb * (1 - ah) + l * cl
        wh = max(sig * vl, sig * vh) + de + hb * (1 - al) + l * ch
        assert max(ul, cl, wl) >= 1 or min(uh, ch, wh) <= 0, (entry, j, av)
    return "interval"


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    tab = list(options())
    print("Candidates", len(tab), "quartics", len({entry[0] for entry in tab}))
    counts = Counter(reject(entry) for entry in tab)
    print("Exclusions", dict(counts))
