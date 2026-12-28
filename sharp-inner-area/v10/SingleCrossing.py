"""Interval tests for uniqueness of the scalene to two-unit transition.

Run with Python 3.10+ and assertions enabled alongside Zones.py and
TransitionsExact.py. Each input endpoint in box() has denominator 100000.
"""

from TransitionsExact import Dual
from Zones import I, F, sq, det, sub, norm2


def box(a, b=None):
    unit = F // 100000
    return I(a * unit, (a if b is None else b) * unit)


def geometry(radius, offset, angle, turn, variable, feasible=False):
    """Independent variables R, s, z = sin(h/2) and l = sin(lambda)."""
    R, s, z, l = [Dual(x, int(variable == i))
                  for i, x in enumerate((radius, offset, angle, turn))]
    f = Dual(box(50000))
    p = (sq(R) - sq(f)).sqrt()
    ca = p * R.inv()
    sa2, ca2 = ((1 - ca) * f).sqrt(), ((1 + ca) * f).sqrt()
    w = (1 - sq(z)).sqrt()
    sh, ch = 2 * z * w, 1 - 2 * sq(z)
    b, c = sa2 * w + ca2 * z, ca2 * w - sa2 * z
    X = (sq(s) - sq(c * R)).sqrt() - R * b
    x0, y0 = X * (b * ch + c * sh), X * (c * ch - b * sh)
    cm1 = (1 - sq(l)).sqrt() - 1
    dx = cm1 * (x0 + R * ch) - l * (y0 - R * sh)
    dy = l * (x0 + R * ch) + cm1 * (y0 - R * sh)
    x, y = x0 + dx, y0 + dy
    # Rotation of A about V1 changes v by (V1-V3) dot (A-A0).
    v = -2 * sh * X * (f * b + p * c) + (-R * ch - p) * dx + (R * sh + f) * dy
    u = p - (sq(s) - sq(v - f)).sqrt()
    d = s - sq(f) + v
    q = s - f
    G = sq(x - u) + sq(y - v) - 4 * sq(q) + sq(v) * d.inv()
    M = R * (-cm1 * (R + X * b) + l * X * c)
    if feasible:
        A, B = (x, y), (u, v)
        X3 = X * (b * ch - c * sh), -X * (c * ch + b * sh)
        V1, V2, V3 = (-R * ch, R * sh), (p, f), (p, -f)
        k = -2 * v * (2 * d + v).inv()
        U, V = (x + u) * f - p, (y + v) * f + f
        X1, X2 = (u + k * U, v + k * V), (x + k * U, y + k * V)
        assert (4 * sq(q) - norm2(sub(X1, X3))).x.l > 0
        assert (4 * sq(q) - norm2(sub(X2, X3))).x.l > 0
        N = [sub(X3, V1), sub(A, V1), sub(A, X1), sub(X2, B),
             sub(V2, B), sub(V2, X3), sub(X2, V3), sub(X1, V3), sub(V1, X3)]
        for a, b0 in zip(N, N[1:]):
            assert det(a, b0).x.l > 0
        for n in N[1:-1]:
            assert det(N[0], n).x.l > 0
    return G.x, G.y, M.y


R = box(56820, 56830)
s = box(76690, 76738)
turns = box(-300, 300)


def test(z):
    values = [geometry(R, s, z, turns, i, i == 0) for i in range(4)]
    gr, gs, gz, gl = (v[1] for v in values)
    mr, ms, mz, ml = (v[2] for v in values)
    slope = I(0, 6 * F)
    p = (sq(R) - box(25000)).sqrt()
    rate = -3 * (1 - sq(z)).sqrt() * (4 * R * p).inv()
    a = gr + slope * gs + rate * gz
    b = mr + slope * ms + rate * mz - ml * a * gl.inv()
    return gr, gs, gz, gl, b


def verify():
    for i in (56820, 56825):
        r = box(i, i + 5)
        ca = (sq(r) - box(25000)).sqrt() * r.inv()
        end = ((1 + ca) * box(50000)).sqrt() * (1 - 2 * ca)
        assert box(4230).l < end.l <= end.r < box(4300).r

    assert geometry(R, s, box(1800), box(0), 2)[1].l > 0
    for i in range(4230, 4300, 10):
        assert geometry(R, s, box(i, i + 10), box(0), 2)[1].r < 0

    bounds = []
    centers = []
    for i in range(1800, 4300, 100):
        g = geometry(box(56825), box(76714), box(i + 50), box(0), 2)[0]
        centers.append(g)
        bounds.append(test(box(i, i + 100)))
    assert centers[0].r < box(-44).r
    assert all(max(-g.l, g.r) < box(45).r for g in centers)
    print(len(bounds), "boxes, scale", F)
    for name, row, limit in zip(("G_R", "G_s", "G_z", "G_l", "M derivative"),
                                zip(*bounds), (310000, 42000, 9000, 30000, 6000)):
        low, high = min(x.l for x in row), max(x.r for x in row)
        print(name, low, high)
        if name in ("G_R", "G_s", "G_z"):
            assert max(-low, high) < box(limit).r
        else:
            assert low > box(limit).l


if __name__ == "__main__":
    verify()
