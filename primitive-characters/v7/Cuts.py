"""Exact arithmetic for the random divisor argument in Section 16.

The analytic sieve and the enclosures for the DHR parameters are inputs.
All cut endpoints in the inner sums are scaled to integers.
"""

from fractions import Fraction as Q
from math import lcm


def down(q):
    assert isinstance(q, Q) and q >= 0
    return Q(int(q * 10**12), 10**12)


def loglower(x):
    t = (x - 1) / (x + 1)
    return sum(2 * t**i / i for i in range(1, 14, 2))


def logupper(x):
    t = (x - 1) / (x + 1)
    return loglower(x) + 2 * t**15 / 15 / (1 - t * t)


def euler_check():
    # gamma lies between H_n-log(n+1) and H_n-log(n).
    n = 4096
    H = sum(Q(1, i) for i in range(1, n + 1))
    lower = H - 12 * logupper(Q(2)) - logupper(Q(n + 1, n))
    upper = H - 12 * loglower(Q(2))
    assert 2 * lower > logupper(Q(1000, 316))
    assert 2 * upper < loglower(Q(1000, 315))


def sigupper(s):
    # v in [1,3]; exp(-2 gamma) < .316
    v = (s - 1) / 2
    assert 1 < v <= 3
    return (
        Q(".316")
        / 2
        * (
            v * v
            - 2 * (v * v * loglower(v) - 2 * v * (v - 1) + (v * v - 1) / 2)
            + max(v - 2, Q(0)) ** 4 / 6
        )
    )


def lower(k, delta, t_1, t_2, m, scale=10**13):
    b = Q(".05") - 7 * delta
    v = Q(".1") + Q("12.5") * delta
    M = Q(".1") - 4 * delta
    z = M + Q(".4") * b
    D = (Q(".5") - t_2) / 2
    E = (Q(".5") - t_1) / 2 + delta / 2
    W = min(D, v + t_1, 2 * v)
    end = E < min(v + t_1, 2 * v)
    assert v < z < W and E < 3 * t_1 and v > 2 * b and E - t_1 < v + t_1
    assert (v - M) / Q(".4") > Q("40.5") * delta
    assert z - (z - M) / Q(".4") > b
    assert delta < Q(".001") and t_1 <= t_2
    # The extra row i=m counts the endpoint when there is no later cut.
    points = [t_1, b, v, M, z, E, W]
    factor = 2 * m * m * lcm(*(w.denominator for w in points))
    t, B, V, M, Z, E, W = [int(w * factor) for w in points]
    assert (W - V) % (m * m) == 0 and (Z - V) % (m * m) == 0 and (E - V) % (m * m) == 0
    ans = 0
    gap = (W - V) // m
    for i in range(m + int(end)):
        l = V + i * gap
        h = E if i == m else l + gap
        u = max(0, E - t) if E - l >= t else 0
        prob = 0
        g = (min(h, Z) - V) // m
        for j in range(m):
            a = V + j * g
            c = a + g
            assert (c - M) % 2 == 0
            A = max(5 * (c - M) // 2, c - t)
            assert 0 < A <= B and c > 2 * B and c - A < V
            w = h - c
            q1 = min(V, w + B)
            q2 = min(V, h - A)
            n = min(q1, w + A) * min(q2, h - B)
            den = (q1 * q2) ** k
            term = (h - a) ** k - (h - c) ** k
            prob += scale * term * (den - n**k) // ((h - V) ** k * den)
        if i == m:
            ans += prob * V**k // E**k
        else:
            ans += (
                prob
                * V**k
                * (h**k - l**k)
                * ((l + t) ** k - u**k)
                // ((l * h) ** k * (l + t) ** k)
            )
    assert 0 <= ans <= scale
    return Q(ans, scale)


def check(k, n, theta):
    theta = Q(theta)
    s1 = Q(".5") / theta
    v = (s1 - 1) / 2
    assert Q(".561") ** 2 < Q(".315") < Q(".316") < Q(".563") ** 2
    if k == 2:
        assert 1 < v < 2 and s1 < Q("4.26645")
        low = (
            Q(".315")
            / 2
            * (v * v - 2 * (v * v * logupper(v) - 2 * v * (v - 1) + (v * v - 1) / 2))
        )
        beta = Q("4.266451")
        breaks = [beta, Q(5), Q("6.25")]
    else:
        beta = Q("2")
        breaks = [beta, Q("3")]
        low = Q(".561") * v
    cost = (beta**k - s1**k) / low
    m, J, T = n, n, n
    gain = 0
    width = Q(".000497") / J
    for l, r in zip(breaks, breaks[1:]):
        for h in range(T):
            s = l + (r - l) * h / T
            S = l + (r - l) * (h + 1) / T
            t1 = Q(".5") / S
            t2 = Q(".5") / s
            mass = (
                sum(
                    lower(k, 2 * j * width + Q(".000001"), t1, t2, m)
                    for j in range(1, J + 1)
                )
                * width
            )
            if k == 2:
                c = Q(".315") * 4 * s * s * ((1 - Q(1) / s) / 4) * mass
                upper = sigupper(S)
            else:
                c = Q(".561") * 2 * s * mass
                upper = Q(".563") * (S - 1) / 2
            gain += down((S**k - s**k) * c / upper / (upper + c))
    bound, loss = (Q(".0447"), Q(".0443")) if k == 2 else (Q(".00102"), Q(".001"))
    assert isinstance(gain, Q) and isinstance(cost, Q)
    assert gain > bound > loss > cost > 0
    print("Dimension", k, "cutoff", theta, "gain at least", gain, "cost below", loss)


euler_check()
check(2, 56, ".11725")
check(1, 56, ".250035")
