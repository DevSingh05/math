"""Vary the transfer of paired jumps with angular displacement.

Keep with Swing.py and use python-flint 0.9.0 with assertions enabled.
"""

from collections import Counter
from Swing import A, J, ctx, pi, span, setup, params, phi, side, base, curvature

ctx.prec = 112
ctx.cap = 2


def check(box, cst):
    t, l, u, q = box
    k, B, i, a = setup(t, l)
    z = (pi - u) / 2
    if u > a or phi(k, u) + phi(k, z) < 2 * i:
        return "outside"
    f, g, chi, C, CC, hf, jf, hg, jg, Fu, Fq, F = base(k, B, i, u, q)
    if not Fq > 0:
        return "Fq"
    if F > 0:
        return "above"
    alpha = -Fu / Fq
    if F.contains(0) and not A(".50") < alpha < A(".86"):
        return "slope"
    if not (pi / 3 < u and z + q / 2 < u and z - q / 2 > 0):
        return "angles"
    if not 0 < chi < A(".5"):
        return "chi"
    xi = -q + (f - g) / 2
    Pqq = -CC * (hf - hg) * (hf - hg) / 8
    top = (cst / 2).tan()
    ss = (2 * chi).sin()
    gap = chi - (f + g) / 2
    if not gap > cst:
        return "gap"

    for sign, h, cur, r0 in [(1, hf, jf, f), (-1, hg, jg, g)]:
        b, a1, c, r, d, j = side(k, B, u, r0, sign, q, xi, chi)
        if not (
            -A(".5") < b < 0
            and 0 < d < c < pi / 2
            and 0 < j < pi / 2
            and 0 < c < a1
            and d < r < a1
            and -b < d
            and j + 2 * chi < pi
            and r - c < pi - 2 * chi
            and r0 > 0
            and a1 - b + cst < pi
        ):
            return "geometry"
        if not (
            2 * k * u.sin() - b.cos() > 0
            and 0 < B * (1 - k) < A(".3")
            and (B * (1 - k)) ** 2 + 4 * k * (B * (r0 / 2).sin()) ** 2 < A(".49")
        ):
            return "radial"
        Pqq += (2 * B - C) * cur / 4 + curvature(k, B, u, b, c, d, j, h / 2, cur / 4, 0)
        if sign == 1:
            pos = (b, a1, c, r, d, j)
            if not 1 - (hf + hg) / 4 - C * (hf - hg) / 4 > 0:
                return "increase"
        else:
            if not -1 + (hf + hg) / 4 - C * (hf - hg) / 4 < 0:
                return "decrease"
            if not (-b < pos[4] and -pos[0] < d):
                return "arc"
        pair = (j / 2).tan()
        end = chi.tan()
        L = r - b
        H = c - b
        V = (d - b).cos() - pair * (d - b).sin()
        if not (1 - V + ((gap / 2).tan() - end) * L.sin() > 0):
            return "cone"
        if F.contains(0):
            if sign == 1:
                Lp = V
                tp = ((a1 - b) / 2).tan()
            else:
                tm = ((a1 - b) / 2).tan()
            if sign == 1:
                L = pi / 2 - i
                # Upper cone at zero displacement, with unmodified masses.
                room = (1 - V) / L.sin() + (gap / 2).tan() - end
                if not room > 0:
                    return "room"
                key = (A(".95") * room).min(A(".105"))
                eps = key * ss
                end += key
                right = gap
            else:
                sub = eps * (1 / j.tan() + 1 / (2 * chi).tan())
                if not pair > (key + top) * (j + 2 * chi).sin() / j.sin():
                    return "pair"
                V -= sub * H.sin()
                L = H
                right = gap - cst
            if sign < 0 and not (1 - V + ((right / 2).tan() - end) * L.sin() > 0):
                return "adjust"
            Z = h * (2 - V + L.cos() - end * L.sin())
            if not Z > 0:
                return "Z"
            if sign == 1:
                Zp = Z
                dec = hf * L.sin()
            else:
                Zm = Z
                inc = hg * (j + 2 * chi).sin() / j.sin() * L.sin()
    if not Pqq > 0:
        return "Pqq"
    if F.contains(0):
        v = z + q / 2
        w = z - q / 2
        Cv = (1 - (k * v.sin()) ** 2).sqrt()
        Cw = (1 - (k * w.sin()) ** 2).sqrt()
        diff = (
            k
            * (1 - k * k)
            * (2 * z).sin()
            * q.sin()
            / (Cv * Cw * (v.cos() * Cw + w.cos() * Cv))
        )
        b, a1, c, r, d, j = side(k, B, u, f.union(g), 1, q, xi, chi)
        tau = (j / 2).tan()
        sc = j.sin()
        deriv = ((d - b).sin() + tau * (d - b).cos()) * (1 + (c - b).sin() / sc) - (
            d - b
        ).sin() * (1 + tau * tau) * B * k * u.sin() * b.sin() / sc
        if not (
            deriv > 0
            and 0 < j < pi / 2
            and 2 * k * u.sin() > b.cos()
            and 0 < d < c < pi / 2
        ):
            return "sides"
        # The loss term is affine in tan(eta/2). Bound the resulting quadratic.
        gain = (2 - Lp - C / B) * diff - hg * deriv * q * hg - key * (dec + inc)
        if not Zp - top * dec > 0:
            return "Zp"
        if (
            not gain
            + top
            * (
                Zp * tm + Zm * tp - inc - dec + top * (inc * tp - dec * tm).max(A(0))
            ).max(A(0))
            < 0
        ):
            return "charge"
        # Strict convexity in the largest half-gap at the merger.
        b, a1, c, r, d, j = pos
        f1 = hf * (alpha - 1) / 2
        g1 = -hg * (1 + alpha) / 2
        f2 = jf * (alpha - 1) ** 2 / 4
        g2 = jg * (1 + alpha) ** 2 / 4
        alpha2 = (
            CC * (f1 + g1) * (f1 + g1) / 4 + (C * (f2 + g2) + 3 * f2 - g2) / 2
        ) / Fq
        f2 += alpha2 * hf / 2
        g2 -= alpha2 * hg / 2
        piuu = (B + 1) * f2 + 2 * B * g2 + curvature(k, B, u, b, c, d, j, 1 + f1, f2, 1)
        if not piuu > 0:
            return "bend"
    return "checked"


def endpoints(start, width, r, umax, h):
    for j in range(1024):
        t = A(start) + A(width) * (j + A(".5 +/- .5")) / 1024
        k, B, i, a = params(t, r)
        assert pi / 3 < A("1.145") < a < A(umax)
        assert k * (1 - t) > (A(".75") - t).sqrt() - (A(".5") - t) / A(3).sqrt()
        z = (pi - A("1.145")) / 2
        assert phi(k, A("1.145")) + phi(k, z) < 2 * i
        K = params(J([t, 1]), r)[0]
        y = params(J([t, 1]), 0)[0]
        assert y[1] > 0 and K[1] > 0 and (K * J([1 - t, -1]))[1] < 0
        assert base(k, B, i, a, h)[-1] > 0
        for m in range(16):
            lam = r * (m + A(".5 +/- .5")) / 16
            k, B, i, a = params(t, lam)
            assert 0 < k < 1 and base(k, B, i, a, h)[-1] > 0, (j, m)
    print("checked 1024 cells")


def run(start, stop, width, lam, umax, limit):
    h = A(limit)
    endpoints(start, width, A(lam), umax, h)
    box = span(start, stop), span(0, lam), span("1.145", umax), span(0, limit)
    stack = [(box, 0)]
    stats = Counter()
    depth = 0
    while stack:
        box, m = stack.pop()
        depth = max(depth, m)
        try:
            verdict = check(box, h)
        except (ValueError, ZeroDivisionError):
            verdict = "subdivide"
        if verdict in ("outside", "above", "checked"):
            stats[verdict] += 1
            continue
        assert m < 36, (m, box, verdict)
        i = max(range(4), key=lambda j: float(box[j].rad()) * [12, 14, 1, 0.66][j])
        x = box[i]
        p = x.mid()
        for a in [x.upper(), x.lower()]:
            stack.append((box[:i] + (p.union(a),) + box[i + 1 :], m + 1))
    print("Leaves", sum(stats.values()), stats, "depth", depth)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    run(".47", ".48", ".01", ".0032", "1.39", ".15")
    run(".48", ".482", ".002", ".003", "1.40", ".17")
