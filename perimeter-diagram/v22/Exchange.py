"""Derivative bounds at the second change of order.

Place beside Onset.py and Two.py. Use Python 3.10 or newer, assertions on.
All computations are rational with outward rounding. Angle inputs
u-a0 and q/2 are represented by their sines.
"""

from Onset import Jet, scaled
from itertools import product
from Two import S, I, num, C, root, add, sub, half
from functools import lru_cache


def interval(a, b=None):
    if b is None:
        b = a
    return I(S * a // 10**6, S * b // 10**6)


def union(*vals):
    return I(min(v.lo for v in vals), max(v.hi for v in vals))


def dot(a, b):
    return a[0] * b[0] + a[1] * b[1]


def perp(p):
    return p[1], -p[0]


def ratio(a, b):
    return a * (1 / b)


def cube(x):
    return x * x * x


@lru_cache(None)
def params(t, lam):
    s = 1 - t
    y = 1 / (2 * s)
    x = 1 - y
    B = 1 / (2 * x)
    a0 = sub(add(y, add(x, x)), 2 * x * C(add(y, x)))
    R0 = 1 / (2 * a0)
    R = R0 - lam
    a = 1 / (2 * R)
    k = R / s
    us = union(sub(a0, interval(900)), a0) if lam.hi else a0
    z = half(us)

    def K(v):
        return 1 - k * C(v) / C(k * v)

    udot = -((us / C(k * us) + z / C(k * z)) / (s * (K(us) - K(z) / 2)))
    adot = a / (R * C(a))
    return a0, R, a, k, B, s, udot, adot


U, Q, L = range(3)
first = [U, Q, L]
second = [(U, U), (U, Q), (Q, Q), (U, L), (Q, L)]
H = num(1) / 2


def bounds(t, lam, r, q):
    a0, R, a, k, B, s, udot, adot = params(t, lam)
    # u, v and f denote sin(u), sin(v_sigma), sin(ell(v_sigma)/B).
    u = add(a0, r)
    ca = C(u)
    z = half(u)
    sides = []
    for side in [1, -1]:
        v = add(z, side * q)
        V = C(k * v)
        f = sub(v, k * v)
        K = 1 - k * C(v) / V
        J = k * (1 - k * k) * v / cube(V)
        KL = C(v) / (s * cube(V))
        dv = [-H, side * H]
        f1 = [K * dv[U], K * dv[Q], v / (s * V)]
        f2 = {(j, l): (J * dv[j] * dv[l] if l != L else KL * dv[j]) for j, l in second}
        # M is the center difference divided by B with the minus side reflected.
        pa = (u * f - ca * C(f), u * C(f) + ca * f)
        M = (-pa[0], 2 * k * u - pa[1])
        r2 = dot(M, M)
        cs = (B * (1 - r2) + 1 / B) * H
        ss = C(cs)
        assert cs.lo > 0 and ss.lo > 0
        pd = tuple(
            (m * (1 - cs / B) + n * (ss / B)) * (1 / r2) for m, n in zip(M, perp(M))
        )
        pc = tuple((m * (cs - 1 / B) + n * ss) * (1 / r2) for m, n in zip(M, perp(M)))
        assert num(0) < pd[1] and num(0) < pc[0]
        assert interval(390000) < pd[0] < interval(425000)
        assert interval(306000) < pc[1] < interval(343000)
        assert interval(50000) < f < interval(60000)
        assert -interval(252000) < pa[0] < -interval(233000)
        tau = ss / (1 + cs)
        N = tuple(n + tau * m for m, n in zip(pc, perp(pc)))

        # Differentiate the two intersecting circles.
        a1 = f1[:]
        a1[U] += 1
        E = [2 * k * ca, num(0), -(2 * u / s)]
        M1 = [[-perp(pa)[0] * a1[j], E[j] - perp(pa)[1] * a1[j]] for j in first]
        d1 = [ratio(dot(w, pc), ss) for w in M1]
        c1 = [ratio(B * dot(w, pd), ss) for w in M1]
        E2 = {(U, U): -2 * k * u, (U, L): -(2 * ca / s)}
        c2, F2 = {}, {}
        for j, l in second:
            M2 = [b * a1[j] * a1[l] - db * f2[j, l] for b, db in zip(pa, perp(pa))]
            M2[1] += E2.get((j, l), num(0))
            dprod = B * d1[j] * d1[l]
            cprod = c1[j] * c1[l]
            F2[j, l] = B * dot(M2, N) - tau * (dprod + cprod)
            c2[j, l] = ratio(B * dot(M2, pd) + dprod - cs * cprod, ss)
        sides.append((f, f1, f2, c1, c2, F2, pd, pc))

    (f, p1, p2, _, _, F2, pd1, pc1), (g, n1, n2, c1, c2, G2, pd2, pc2) = sides
    # Chain rule for chi(M), signed disappearing arc and perimeter.
    sn = (f + g) / root(2 * (1 + C(f) * C(g) + f * g))
    chi = B * sn
    assert interval(316000) < chi < interval(335000)
    dchi = C(sn) / (2 * C(chi))
    echi = chi * (1 - sn * sn) / (4 * cube(C(chi))) - sn / (4 * B * C(chi))
    m1 = [B * (p1[j] + n1[j]) for j in first]
    h1 = [(p1[j] - n1[j]) * H - dchi * m1[j] - c1[j] for j in first]
    h1[Q] -= 1
    h2, P2 = {}, {}
    for j, l in second:
        m2 = B * (p2[j, l] + n2[j, l])
        cc = dchi * m2 + echi * m1[j] * m1[l]
        h2[j, l] = (p2[j, l] - n2[j, l]) * H - cc - c2[j, l]
        P2[j, l] = 2 * (m2 - cc) + F2[j, l] + G2[j, l]
    # Pq follows by Pq(u,0)=0 and the Pqq tests on the full grid.
    assert h1[Q].hi < 0
    du = ratio(h1[U], -h1[Q])
    dl = ratio(h1[L], -h1[Q])
    Pq = interval(0, 660) if q.hi else num(0)

    def turn(W, j):
        dh = du if j == U else dl
        return (
            W[U, j]
            + W[U, Q] * dh
            + (W[U, Q] if j == U else W[Q, L]) * du
            + W[Q, Q] * du * dh
        )

    vu = turn(P2, U) + Pq * ratio(turn(h2, U), -h1[Q])
    vl = turn(P2, L) + Pq * ratio(turn(h2, L), -h1[Q])
    W = vl + (vu * adot + vu * udot) * H
    return dict(
        udot=udot,
        adot=adot,
        Pqq=P2[Q, Q],
        Mu=h1[U],
        Mq=h1[Q],
        du=du,
        dl=dl,
        vu=vu,
        vl=vl,
        W=W,
        pd=union(pd1[0], pd2[0]),
        pc=union(pc1[0], pc2[0]),
    )


def given(t):
    a0, R, a, k, B, s, udot, adot = params(t, num(0))
    # At the critical zero, d Psi/dt = -(Psi / e)' / (4 s^2).
    e = root(1 - 1 / (2 * s))

    def K(v):
        return 1 - k * C(v) / C(k * v)

    z = half(a0)
    G = 2 * B * (K(a0) - K(z) / 2)
    v = scaled(Jet(e, 1))
    return G * (v.v * e), G * (-v.d) * (1 / (4 * s * s))


def split(a, b, n):
    return [
        interval(a + (b - a) * j // n, a + (b - a) * (j + 1) // n) for j in range(n)
    ]


def verify():
    table = dict(
        udot=(-28, -26),
        adot=(6, 7),
        Pqq=(15, 22),
        Mu=(78, 88),
        Mq=(-123, -120),
        du=(64, 73),
        vu=(120, 240),
        vl=(-6500, -5400),
    )
    n = 0
    for t in split(452970, 453000, 4):
        assert given(t)[0] < interval(500)
        for lam, r, q in product(
            split(0, 30, 4), split(-900, 210, 4), split(0, 1100, 4)
        ):
            row = bounds(t, lam, r, q)
            for key, (a, b) in table.items():
                scale = 1 if key in ("udot", "adot") else 100
                assert num(a) < scale * row[key] < num(b), (
                    key,
                    row[key].lo,
                    row[key].hi,
                )
            n += 1
    print(n, "boxes verified for the tilt and displacement derivatives")
    left = 452972805653380122398878
    t = I(left * (S // 10**24), (left + 1) * (S // 10**24))
    row = bounds(t, num(0), num(0), num(0))
    rise = given(t)[1]
    W = row["W"]
    width = rise / (-W)
    assert 10207 * S < 1000 * rise.lo and 1000 * rise.hi < 10209 * S
    assert -78391 * S < 1000 * W.lo and 1000 * W.hi < -78389 * S
    assert 130220065040127067 * S < 10**18 * width.lo
    assert 10**18 * width.hi < 130220065040127068 * S
    print("Tie derivative", width.lo, width.hi, "/", S)


if __name__ == "__main__":
    verify()
