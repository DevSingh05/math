"""Arithmetic inputs to the proofs. Python 3.8+, no external dependencies."""

from itertools import permutations, product
from math import isqrt
from fractions import Fraction


def prime(p):
    return p > 1 and all(p % a for a in range(2, isqrt(p) + 1))


def f(t):
    return t**3 + t**2 - 2*t - 1


def disc(a, b, c):
    return a*a*b*b - 4*b**3 - 4*a**3*c - 27*c*c + 18*a*b*c


def times(x, y):
    """Multiplication in Z[theta]. Coefficients in increasing degree."""
    z = [0] * 5
    for i, u in enumerate(x):
        for j, v in enumerate(y):
            z[i+j] += u*v
    for k in (4, 3):
        z[k-3] += z[k]
        z[k-2] += 2*z[k]
        z[k-1] -= z[k]
    return tuple(z[:3])


def norm(x):
    a, b, c = [times(x, e) for e in ((1, 0, 0), (0, 1, 0), (0, 0, 1))]
    return sum(a[i]*(b[(i+1)%3]*c[(i+2)%3] - b[(i+2)%3]*c[(i+1)%3])
               for i in range(3))


def reduce_coeff(x, n):
    return tuple(a % n for a in x)


def base_curve():
    assert disc(1, -2, -1) == 49
    assert 16*disc(3, -18, -27) == 16*49*3**6 == 571536
    for p in (2, 3):
        assert all(f(a) % p for a in range(p))
    assert all((f(a) - (a-2)**3) % 7 == 0 for a in range(7))
    for a, b in [(-2, Fraction(-3, 2)), (-1, 0), (1, Fraction(4, 3))]:
        assert f(a)*f(b) < 0
    assert [27*f(i) % 8 for i in range(8)] == [5, 5, 5, 7, 5, 1, 5, 3]
    u = (-2, 0, 1)
    assert norm(u) == 1
    squares = [reduce_coeff(times(x, x), 4) for x in product(range(2), repeat=3)]
    assert ["".join(map(str, s)) for s in squares] == [
        "000", "333", "001", "132", "100", "031", "121", "210"]
    for z, expected in [((15, -3, 0), (3, 0, 2)), ((1, 0, 0), (2, 0, 1))]:
        assert reduce_coeff(times(u, z), 4) == expected
        assert expected not in squares
    print("Cubic discriminants, residue degrees, real signs and dyadic exclusions passed.")


def symbol(x, p, order=2):
    assert x % p and (p-1) % order == 0
    z = pow(x, (p-1)//order, p)
    return -1 if z == p-1 else z


def quartic(ell, beta, z, roots, values, signs):
    assert prime(ell) and ell % 168 == 1
    a, b, c = beta
    assert c > 0 and b*b < 4*a*c and norm(beta) == ell
    assert reduce_coeff(times(z, z), 8) == reduce_coeff(beta, 8)
    w = (1, 0, 0)
    for _ in range(13):
        w = reduce_coeff(times(w, beta), 3)
    assert w == (1, 0, 0)  # beta^13 = 1 in F_27
    assert pow(a+2*b+4*c, 3, 7) == 1
    assert len(set(roots)) == 3 and all(f(x) % ell == 0 for x in roots)
    assert tuple((x*x-2) % ell for x in roots) == roots[1:] + roots[:1]
    assert tuple((a+b*x+c*x*x) % ell for x in roots) == values
    assert values[0] == 0 and all(symbol(x, ell) == -1 for x in values[1:])
    assert tuple(symbol(s, ell, 4) for s in (2, 3, 7)) == signs
    # Check the half-point and tangent computation for each ordering.
    square_root = {x*x % ell: x for x in range(ell)}
    for i, j, k in permutations([3*x % ell for x in roots]):
        assert symbol(i-j, ell) == 1
        u, v = square_root[(i-j) % ell], square_root[(i-k) % ell]
        x, y = (i+u*v) % ell, (u*v*(u+v)) % ell
        assert (y*y - (x**3 + 3*x*x - 18*x - 27)) % ell == 0 and y
        slope = (3*x*x + 6*x - 18)*pow(2*y, -1, ell) % ell
        assert (slope*slope - 3 - 2*x) % ell == i
        assert (slope*(x-i) - y) % ell == 0
    print(f"Prime {ell} passed. Spin -1, split E[4], quartic values {signs}.")


def mixed_quartic():
    w = 41
    assert prime(w) and w % 4 == 1 and w % 7 == 6
    assert tuple(symbol(s, w) for s in (2, 3, 7, 2689)) == (1, -1, -1, -1)
    assert w*2689 == 110249
    print("Partial prime 41 cancels both negative quartic signs.")


# Polynomials over F_7. The empty tuple represents zero.
def trim(a):
    z = [n % 7 for n in a]
    while z and not z[-1]:
        z.pop()
    return tuple(z)


def add(a, b, coeff=1):
    return trim((a[i] if i < len(a) else 0) + coeff*(b[i] if i < len(b) else 0)
                for i in range(max(len(a), len(b))))


def mul(a, b):
    z = [0]*(len(a)+len(b))
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            z[i+j] += x*y
    return trim(z)


def rem(a, b):
    assert b
    while len(a) >= len(b):
        c = -a[-1]*pow(b[-1], -1, 7)
        a = add(a, (0,)*(len(a)-len(b)) + b, c)
    return a


def power(a, n, modulus):
    out = (1,)
    while n:
        if n % 2:
            out = rem(mul(out, a), modulus)
        a = rem(mul(a, a), modulus)
        n //= 2
    return out


def degree_twelve():
    assert not {2, 5}.intersection(pow(i, 3, 7) for i in range(7))
    t, a, b = (0, 1), (1, 0, 0, 0, 1), (2, 1)
    v = add(mul(mul(a, a), a), mul(mul(b, b), b), 2)
    assert len(v) == 13 and v[-1] == 1
    assert power(t, 7**12, v) == t
    for j in (4, 6):
        x, y = v, add(power(t, 7**j, v), t, -1)
        while y:
            x, y = y, rem(x, y)
        assert len(x) == 1
    # In k[t]/(v), set eta = -(t^4+1)/(t+2). Evaluate the two
    # conjugates at the residue of t and test their quadratic characters.
    size = 7**12
    eta = rem(mul(mul((6,), a), power(b, size-2, v)), v)
    assert power(eta, 3, v) == (2,) and power(eta, 7**3, v) == eta
    assert not rem(add(a, mul(eta, b)), v)
    assert rem(a, b) == (3,) and symbol(3, 7) == -1
    for j in (1, 2):
        conjugate = rem(add(a, mul(power(eta, 7**j, v), b)), v)
        assert power(conjugate, (size-1)//2, v) == (6,)
    assert ((size-1)//6) % 4 == 0
    print("Degree 12 over F_7 passed. Irreducible, both conjugates nonsquare.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    base_curve()
    quartic(19993, (2, 1, 24), (3, 1, 1), (2893, 12373, 4726),
            (0, 5889, 14229), (1, 1, 1))
    quartic(2689, (4, 3, 9), (3, 2, 1), (2203, 2251, 923),
            (0, 1637, 1106), (1, -1, -1))
    mixed_quartic()
    degree_twelve()
