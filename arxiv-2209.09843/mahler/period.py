"""Exact arithmetic for the Hermite majorant in Period.md, using Python 3."""

from fractions import Fraction as Q
from math import comb, factorial


def check():
    moments = [
        sum(
            (comb(j, a) * comb(j - a, b)) ** 2
            for a in range(j + 1)
            for b in range(j - a + 1)
        )
        for j in range(6)
    ]
    assert moments == [1, 3, 15, 93, 639, 4653]
    nodes = [1, 4, 8]
    values = [Q(4507, 9261), Q(79, 216), Q(405, 2744)]
    slopes = [-Q(34, 441), -Q(1, 36), -Q(5, 196)]
    for j, m in enumerate(moments):
        assert m == sum(
            a * x**j + b * j * x**j / x for x, a, b in zip(nodes, values, slopes)
        )
    logterm = 2 * values[1] + 3 * values[2]
    constant = sum(b / x for b, x in zip(slopes, nodes))
    assert logterm == Q(86999, 74088)
    assert constant == -Q(1231, 14112)
    assert sum(Q(7, 10) ** i / factorial(i) for i in range(4)) > 2
    assert logterm * Q(7, 10) + constant < Q(95, 128)
    assert 3 * (Q(1, 4) - Q(1, 4) ** 3 / 6) == Q(95, 128)
    print("Six moments and the Hermite majorant checked exactly.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use assertions")
    check()


# Optional finite cross-check of the symbolic identities of §4. Integers encode
# polynomials over F_2 as coefficient bits, least significant coefficient first.
def mul(a, b):
    c = 0
    while b:
        j = (b & -b).bit_length() - 1
        c ^= a << j
        b ^= 1 << j
    return c


def mod(a, b):
    assert b > 0
    while a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length() - b.bit_length())
    return a


def exact_div(a, b):
    q = 0
    while a.bit_length() >= b.bit_length():
        j = a.bit_length() - b.bit_length()
        q |= 1 << j
        a ^= b << j
    assert a == 0
    return q


def shift(a):
    b = 0
    for j in reversed(range(a.bit_length())):
        b = b ^ (b << 1) ^ ((a >> j) & 1)
    return b


def square_signatures(limit):
    from math import gcd

    D = [0, 1]
    for j in range(2, 2 * limit + 5):
        D.append(D[-1] ^ (D[-2] << 1))
    table = {}
    for v in range(7, limit + 3):
        for i in range(1, (v + 1) // 2):
            if gcd(i, v) != 1:
                continue
            e = int(len({0, i % 3, v % 3}) == 3)
            d = v - 2 * e
            if d < 7 or d > limit:
                continue
            u = i if v % 2 == 0 or i % 2 else v - i
            if v % 2:
                R = (1 << u) ^ (1 << v) ^ D[u + v]
            else:
                R = 1 ^ (1 << v) ^ (D[v - 2 * u] << u)
            if e:
                R = exact_div(R, 5)
            assert R.bit_length() == d + 1
            # Direct substitution of Z=w+w², where w=X^u for v odd
            # and w=X^(-u)=1+X^(v-u) for v even.
            base = 1 ^ (1 << u) ^ (1 << v)
            if e:
                base = exact_div(base, 7)
            w = (1 << u) if v % 2 else (1 ^ (1 << (v - u)))
            Z = w ^ mul(w, w)
            x = 0
            for j in reversed(range(R.bit_length())):
                x = mod(mul(x, Z) ^ ((R >> j) & 1), base)
            assert not x
            assert (d, R) not in table
            if d % 2 == 0:
                assert (d, shift(R)) not in table
            table[d, R] = (u, v)
    print(len(table), "normalized base signatures cross-checked through degree", limit)


if __name__ == "__main__":
    square_signatures(64)
