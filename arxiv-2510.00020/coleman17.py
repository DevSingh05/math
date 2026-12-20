"""Frobenius reduction at 67 for the Fermat curve of degree 17."""

from math import comb
from fractions import Fraction
from local13 import gf, ZZ
import itertools
from functools import lru_cache

P = 67
Q = P * P
pairs = [(3 * j % 17, j) for j in range(1, 17) if 3 * j % 17 + j < 17]


@lru_cache(None)
def reduce_form(i, j):
    # Coordinates X^17+Y^17=1, r=X^17, omega=X^(i-17)Y^(j-1)dY.
    # Write the first two terms of Frobenius pullback relative to omega'.
    a, b = 17 - i, 17 - j

    def residue(v):
        v = Fraction(v)
        return v.numerator * pow(v.denominator, -1, Q) % Q

    coeff = {
        k: P * comb(4 * j - 1, k - 4 * i + 67) * (-1) ** (k - 4 * i + 67)
        for k in range(4 * i - 67, 4 * (i + j) - 67)
    }
    c = coeff.copy()
    for k, w in coeff.items():
        for h in range(1, P):
            c[k + h - P] = c.get(k + h - P, 0) + w * Fraction(i - 17, 17) * (-1) ** (
                h + 1
            ) * comb(P, h)
    exact = {}

    def divide(v, d):
        return Fraction(v, d)

    for k in range(min(c), 0):
        t = divide(-c.get(k, 0), a + 17 * k)
        exact[k] = t
        c[k + 1] = c.get(k + 1, 0) - (a + b + 17 * k) * t
    for k in range(max(c), 0, -1):
        t = divide(c.get(k, 0), a + b + 17 * (k - 1))
        exact[k - 1] = t
        c[k - 1] = c.get(k - 1, 0) + (a + 17 * (k - 1)) * t
    if i + j < 17:
        assert residue(c[0]) % P == 0 and all(
            residue(v) % P == 0 for v in exact.values()
        )
    return residue(c[0]), {k: residue(v) for k, v in exact.items() if residue(v)}


# Arithmetic in a monic polynomial quotient modulo 67^2.
class Ring:
    def __init__(self, h):
        self.n = len(h) - 1
        self.h = h
        self.zero = self.val(0)
        self.one = self.val(1)
        self.T = self.val([0, 1])
        d = self.n
        tr = [d]
        for k in range(1, d):
            tr.append(
                (-k * h[d - k] - sum(h[d - j] * tr[k - j] for j in range(1, k))) % Q
            )
        self.tr = tr

    def val(self, u):
        if isinstance(u, int):
            u = [u]
        w = list(u)
        while len(w) > self.n:
            c = w.pop()
            if c:
                for i in range(self.n):
                    w[len(w) - self.n + i] -= c * self.h[i]
        return tuple(v % Q for v in w + [0] * (self.n - len(w)))

    def add(self, *args):
        return tuple(sum(v) % Q for v in zip(*args))

    def sc(self, u, c):
        return tuple(x * c % Q for x in u)

    def sub(self, u, v):
        return self.add(u, self.sc(v, -1))

    def mul(self, u, v):
        w = [0] * (2 * self.n - 1)
        for i, a in enumerate(u):
            if a:
                for j, b in enumerate(v):
                    w[i + j] += a * b
        return self.val(w)

    def power(self, u, k):
        if k < 0:
            v = self.power(u, (P**self.n - 1) * P - 1)
            assert self.mul(u, v) == self.one
            return self.power(v, -k)
        out = self.one
        while k:
            if k % 2:
                out = self.mul(out, u)
            k //= 2
            if k:
                u = self.mul(u, u)
        return out

    def trc(self, u):
        return sum(a * b for a, b in zip(u, self.tr)) % Q

    def evaluate(self, f, x):
        out = self.zero
        for c in f[::-1]:
            out = self.add(self.mul(out, x), self.val(c))
        return out


def logs(R, X, Y, indices=pairs):
    """Sum of integrals from a cusp for an unramified orbit, divided by 67."""
    power, mul, sc = R.power, R.mul, R.sc
    assert R.add(power(X, 17), power(Y, 17)) == R.one
    # Frobenius on the residue field, lifted by Newton.
    t = power(R.T, P)
    v = R.evaluate(R.h, t)
    dv = R.evaluate([j * c for j, c in enumerate(R.h)][1:], t)
    sig = R.sub(t, mul(v, power(dv, -1)))
    assert R.evaluate(R.h, sig) == R.zero
    delta = R.sub(power(Y, P), R.evaluate(Y, sig))
    assert all(c % P == 0 for c in delta)
    Xp, Yp = power(X, P), power(Y, P)
    r = power(X, 17)
    ri = power(r, -1)
    t = R.one
    tab = {0: t}
    for k in range(1, 135):
        tab[k] = mul(tab[k - 1], r)
        tab[-k] = mul(tab[1 - k], ri)

    def exact(i, j, terms):
        w = R.add(*(sc(tab[k], v) for k, v in terms.items()))
        return R.trc(mul(mul(power(X, 17 - i), power(Y, 17 - j)), w))

    results = []
    for i, j in indices:
        u, S = reduce_form(i, j)
        v, T = reduce_form(17 - i, 17 - j)
        assert u * v % Q == Q - P
        local = R.trc(mul(delta, mul(power(Xp, i - 17), power(Yp, j - 1))))
        value = (exact(i, j, S) + u * exact(17 - i, 17 - j, T) - local) % Q
        assert value % P == 0
        results.append(value // P)
    return results


def center(h, a):
    R = Ring(h)
    scale = pow(-a, -1, Q)
    Y = R.sc(R.T, scale)
    X0 = R.sc(R.sub(R.one, R.T), scale)
    err = R.sub(R.add(R.power(X0, 17), R.power(Y, 17)), R.one)
    X = R.sub(X0, R.sc(R.mul(err, R.power(X0, -16)), pow(17, -1, Q)))
    return R, X, Y


def checked_logs(R, X, Y):
    first = logs(R, X, Y)
    second = logs(R, Y, X, [(j, i) for i, j in pairs])
    assert all((x + y) % P == 0 for x, y in zip(first, second))
    return first


def packet(h, a, e):
    """Contributions from a simple cluster or a whole double cluster."""
    if h in ([0, 1], [66, 1]):
        assert a == 66 and e == 1

        def cusp(l):
            A = a + P * l
            v = ((1 + pow(A, 17, Q)) * pow(17, -1, Q)) % Q
            assert v % P == 0
            return [
                (
                    v // P
                    if h == [0, 1] and j == 1
                    else -v // P
                    if h == [66, 1] and i == 1
                    else 0
                )
                % P
                for i, j in pairs
            ]

        return cusp
    R, X, Y = center(h, a)
    base = checked_logs(R, X, Y)
    power, mul, sc, sub, add = R.power, R.mul, R.sc, R.sub, R.add
    U, V = R.T, sub(R.one, R.T)
    f = [
        sc(add(power(U, 17 - i), sc(power(V, 17 - i), (-1) ** i)), comb(17, i))
        for i in range(4)
    ]
    inv = power(f[e], -1)
    slope = mul(power(Y, 16), power(X, -17))
    jets = []
    for i, j in pairs:
        w = mul(power(X, i - 17), power(Y, j - 1))
        dw = mul(w, add(sc(power(Y, -1), j - 1), sc(slope, 17 - i)))
        jets.append((w, dw))

    def get(l):
        A = a + P * l
        c = add(f[0], R.val(pow(A, 17, Q)))
        assert all(x % P == 0 for x in c)
        if e == 1:
            t1 = sc(mul(c, inv), -1)
            t2 = R.zero
        else:
            assert e == 2 and all(x % P == 0 for x in f[1])
            t1 = mul(sub(mul(f[3], mul(c, inv)), f[1]), inv)
            t2 = sc(mul(c, inv), -2)
        dy = sub(sc(add(sc(U, e), t1), pow(-A, -1, Q)), sc(Y, e))
        half = sc(t2, pow(2 * A * A, -1, Q))
        return [
            (e * b + R.trc(add(mul(w, dy), mul(dw, half))) // P) % P
            for b, (w, dw) in zip(base, jets)
        ]

    return get


def partial(a, H, fs, subset, packets, project):
    # Only one branch at each point of the repeated quadratic is selected.
    assert a == 20 and len(H) in (3, 7)
    R, X, Y = center([34, -1, 1], a)
    U = R.T
    V = R.sub(R.one, U)
    F = R.add(R.power(U, 17), R.power(V, 17))
    lvals = [l for l in range(P) if R.add(F, R.val(pow(a + P * l, 17, Q))) == R.zero]
    assert lvals == [31]
    l = lvals[0]
    A = a + P * l
    base = checked_logs(R, X, Y)
    for s, (h, e), get in zip(subset, fs, packets):
        if s == e:
            base = [(x + y) % P for x, y in zip(base, get(l))]
        elif s:
            assert h == [1, 66, 34] and s == 1 and e == 2
    d = R.power(R.sub(R.one, R.sc(U, 2)), -1)
    for z in range(P):
        dy = R.sub(R.sc(R.add(U, R.sc(d, P * z)), pow(-A, -1, Q)), Y)
        assert all(c % P == 0 for c in dy)
        v = [
            (b + R.trc(R.mul(dy, R.mul(R.power(X, i - 17), R.power(Y, j - 1)))) // P)
            % P
            for b, (i, j) in zip(base, pairs)
        ]
        assert any(project(v))


def factors(a):
    f = [(-1) ** i * comb(17, i) % P for i in range(16, 0, -1)] + [
        (1 + pow(a, 17, P)) % P
    ]
    fs = gf.gf_factor(f, P, ZZ)[1]
    check = [1]
    for g, e in fs:
        assert e <= 2 and gf.gf_irreducible_p(g, P, ZZ)
        for _ in range(e):
            check = gf.gf_mul(check, g, P, ZZ)
    assert check == gf.gf_monic(f, P, ZZ)[1]
    return fs


def boundary():
    fs = factors(0)
    rows = []
    assert len(fs) == 8
    for h, e in fs:
        assert len(h) == 3 and e == 1 and h == gf.gf_compose(h, [P - 1, 1], P, ZZ)
        R = Ring(h[::-1])
        y = R.mul(R.sub(R.one, R.T), R.power(R.T, -1))
        row = []
        for i, j in pairs:
            k = 17 - i - j
            row.append(R.trc(R.mul(R.power(y, j), R.power(R.add(R.one, y), k))) % P)
        rows.append(row)
    assert 17 - sum(pairs[0]) == 13 and all(17 - i - j < 13 for i, j in pairs[1:])
    total = 0
    for d in range(1, 5):
        for subset in itertools.combinations(rows, d):
            total += 1
            assert any(sum(v) % P for v in list(zip(*subset))[1:])
    assert total == 162
    assert {2, 4, 6, 8} <= {j for i, j in pairs}


def sieve():
    gr = checked_logs(*center([1, -1, 1], -1))
    assert gr == [44, 4, 39, 23, 44, 29, 20, 17]

    def project(v):
        return tuple((a * gr[0] - b * v[0]) % P for a, b in zip(v[1:], gr[1:]))

    n = singles = 0
    found = []
    for a in range(1, P):
        fs = factors(a)
        packets = [packet(h[::-1], a, e) for h, e in fs]
        F0, F1 = [[get(k) for get in packets] for k in (0, 1)]
        for tab in (F0, F1):
            assert all(sum(vals) % P == 0 for vals in zip(*tab)), (a, tab)
        for subset in itertools.product(*[range(e + 1) for h, e in fs]):
            d = sum((len(h) - 1) * s for s, (h, e) in zip(subset, fs))
            if d not in (2, 4, 6, 8):
                continue
            H = [1]
            for s, (h, e) in zip(subset, fs):
                for _ in range(s):
                    H = gf.gf_mul(H, h, P, ZZ)
            if H != gf.gf_compose(H, [P - 1, 1], P, ZZ):
                continue
            n += 1
            if any(s and s < e for s, (h, e) in zip(subset, fs)):
                partial(a, H, fs, subset, packets, project)
                singles += 1
                continue

            def vec(table):
                return [
                    sum(v) % P
                    for v in zip(*(row for row, s in zip(table, subset) if s))
                ]

            z = project(vec(F0))
            b = project(vec(F1))
            opts = [
                l
                for l in range(P)
                if all((u + l * (v - u)) % P == 0 for u, v in zip(z, b))
            ]
            if opts:
                assert a == 66 and opts == [66] and b != z
                found.append(H)
    U, G = [1, P - 1, 0], [1, P - 1, 1]
    assert (n, singles) == (326, 2)
    assert sorted(found) == sorted([U, G, gf.gf_mul(U, G, P, ZZ)])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    boundary()
    sieve()
    print(
        "Exponent 17: two Frobenius lifts agree. 326 unit cases and 162 zero-residue cases passed."
    )
