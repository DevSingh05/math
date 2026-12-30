"""Two-cut chains at variable largest half-gap and the rotated dual.

Run with python-flint 0.9.0 and assertions enabled.
"""

from collections import Counter
from flint import arb as A, arb_series as J, ctx

ctx.prec = 112
ctx.cap = 3
pi = A.pi()


def span(a, b):
    return A(a).union(A(b))


def params(t, l):
    s = 1 - t
    x = 1 - 1 / (2 * s)
    i = x.asin()
    B = 1 / (2 * x)
    beta = (1 - x).asin()
    a0 = beta + 2 * i - (2 * x * (beta + i).cos()).asin()
    R = 1 / (2 * a0.sin()) - l
    return R / s, B, i, (1 / (2 * R)).asin()


def setup(t, l):
    kl, Bl, il, _ = params(t.lower(), l.upper())
    kh, B, ih, _ = params(t.upper(), l.lower())
    aleft = params(t.lower(), l.lower())[-1]
    aright = params(t.upper(), l.upper())[-1]
    return kl.union(kh), Bl.union(B), il.union(ih), aleft.union(aright)


def angle(k, v):
    return v - (k * v.sin()).asin()


def phi(k, v):
    return angle(k.upper(), v.lower()).union(angle(k.lower(), v.upper()))


def base(k, B, i, u, q):
    z = (pi - u) / 2
    v = z + q / 2
    w = z - q / 2
    f = phi(k, v)
    g = phi(k, w)
    chi = (B * ((f + g) / 2).sin()).asin()
    avg = (f + g) / 2
    C = B * avg.cos() / chi.cos()
    CC = chi.tan() * (C * C - 1)

    def der(v):
        V = (1 - (k * v.sin()) ** 2).sqrt()

        def K(k, v):
            return 1 - k * v.cos() / (1 - (k * v.sin()) ** 2).sqrt()

        h = K(k.upper(), v.lower()).union(K(k.lower(), v.upper()))
        return h, k * (1 - k * k) * v.sin() / V**3

    hf, jf = der(v)
    hg, jg = der(w)
    Fu = -1 + (C * (hf + hg) + 3 * hf - hg) / 4
    Fq = 1 - (C * (hf - hg) + 3 * hf + hg) / 4
    F = q + pi / 2 - u + i - chi - (3 * f - g) / 2
    return f, g, chi, C, CC, hf, jf, hg, jg, Fu, Fq, F


def side(k, B, u, f, sign, q, xi, chi):
    U = k * u.sin()
    b = f - pi / 2 + u
    X = -b.sin()
    Y = 2 * U - b.cos()
    D = 2 * B * U * (
        (1 - k) * u.sin() - 2 * (f / 2).sin() * (u + f / 2 - pi / 2).sin()
    ) + 1 / (2 * B)
    j = D.acos()
    d = (X / Y).atan() + (j.sin() / (B - D)).atan()
    c = j + d
    r = pi / 2 - chi - sign * xi
    a = pi / 2 + sign * q - f
    return b, a, c, r, d, j


def curvature(k, B, u, b, c, d, j, hp, hpp, up):
    s = j.sin()
    p = (j / 2).tan()
    L = (d - b).cos() - p * (d - b).sin()
    M = -(d - b).sin() - p * (d - b).cos()
    Y = -d.sin() - p * d.cos()
    dp = (2 * k * u.cos() * c.cos() * up - (c - b).sin() * hp) / s
    cp = B * (2 * k * u.cos() * d.cos() * up - (d - b).sin() * hp) / s
    return B * (M * hp**2 - L * hpp - 2 * k * u.sin() * Y * up) - p * (
        B * dp * dp + cp * cp
    )


def check(box):
    # In side(), (b,a1,c,r,d,j) are (alpha,b,c,z,d,c-d) in the paper.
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
    cst = A(".08")
    eps = A(".049")
    gap = chi - (f + g) / 2
    if not (gap > cst and 0 < hg and 0 < hf):
        return "gap"
    # At the merger the two paired jumps can be redistributed.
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
                end += eps / (2 * chi).sin()
                L = pi / 2 - i
                right = gap
            else:
                sub = eps * (1 / j.tan() + 1 / (2 * chi).tan())
                if not pair > sub:
                    return "pair"
                V -= sub * H.sin()
                L = H
                right = gap - cst
            if not (1 - V + ((right / 2).tan() - end) * L.sin() > 0):
                return "adjust"
            Z = h * (2 - V + L.cos() - end * L.sin())
            if not Z > 0:
                return "Z"
            if sign == 1:
                Zp = Z
                loss = eps * hf * L.sin() / (2 * chi).sin()
            else:
                Zm = Z
                loss += hg * sub * L.sin()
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
        gain = (2 - Lp - C / B) * diff - hg * deriv * q * hg - loss
        if not gain + (Zp * tm + Zm * tp) * (cst / 2).tan() < 0:
            return "charge"
        # Second derivative of the value along F=0 at fixed t and R.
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


def endpoints():
    for j in range(1024):
        t = A(".453") + A(".017") * (j + A(".5 +/- .5")) / 1024
        r = A(".0035")
        k, B, i, a = params(t, r)
        assert pi / 3 < A("1.15") < a < A("1.345")
        assert k * (1 - t) > (A(".75") - t).sqrt() - (A(".5") - t) / A(3).sqrt()
        z = (pi - A("1.15")) / 2
        assert phi(k, A("1.15")) + phi(k, z) < 2 * i
        K = params(J([t, 1]), r)[0]
        y = params(J([t, 1]), 0)[0]
        assert y[1] > 0 and K[1] > 0 and (K * J([1 - t, -1]))[1] < 0
        for m in range(16):
            lam = r * (m + A(".5 +/- .5")) / 16
            k, B, i, a = params(t, lam)
            assert 0 < k < 1 and base(k, B, i, a, A(".12"))[-1] > 0, (j, m)
    print("checked 1024 cells")


def run():
    box = span(".453", ".47"), span(0, ".0035"), span("1.15", "1.345"), span(0, ".12")
    stack = [(box, 0)]
    stats = Counter()
    depth = 0
    while stack:
        box, m = stack.pop()
        depth = max(depth, m)
        try:
            verdict = check(box)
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
    endpoints()
    run()
