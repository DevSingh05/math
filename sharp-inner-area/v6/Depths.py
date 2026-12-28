"""Reciprocal-depth tests for the candidate ranges using bracket.py."""

from bracket import interval, Q, pi, root3, arcsin, terminal

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

for i, j in [(56730, 23340), (56780, 23310)]:
    R = interval(Q(i, 100000))
    t = interval(Q(j, 100000))
    v = terminal(R, t) - pi * t * t
    assert v.hi < 0
    print("upper", i, j, v.bounds())

for i, j in [(56785, 23290), (56820, 23273), (56840, 23262), (56860, 23250)]:
    R = interval(Q(i, 100000))
    t = interval(Q(j, 100000))
    s = 1 - t
    q = interval(Q(1, 2)) - t
    assert ((s * s - q * q).root() - q / root3).hi < R.lo
    z = R * root3 / 2
    F = s * s * (pi / 3 - arcsin(z / s)) - z * ((s * s - z * z).root() - R / 2)
    v = 3 * F - pi * t * t
    assert v.lo > 0
    print("lower", i, j, v.bounds())
