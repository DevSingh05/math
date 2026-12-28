"""Exact checks of signed Jacobi indices in prime-power cyclotomic towers.
Python 3.10+ with SymPy. Run with assertions enabled. No external data.
The first check is by integer determinants of binary Jacobi divisors.
The second evaluates products of signed Jacobi sums by direct counting.
Neither check gives a proof of the prime distribution.
"""
import math
from sympy import Matrix, isprime
from sympy.matrices.normalforms import hermite_normal_form


def orbit(u, D, d):
    return min(u * a % d for a in D)


def check_lattice(ell, n, gen, expected=None):
    d = ell**n
    G = [u for u in range(d) if math.gcd(u, ell) == 1]
    assert isprime(ell) and ell % 2 and gen in G
    D = sorted({pow(gen, j, d) for j in range(len(G))})
    f = len(D)
    assert f % 2
    reps = sorted({min(orbit(u, D, d), orbit(-u, D, d)) for u in G})
    r = len(reps)
    assert 2 * r * f == len(G)
    # Integer coefficients of d times the projected theta(a).
    numerators = [
        [sum((-u * a * v) % d for v in D) for u in reps]
        for a in range(d)
    ]

    def column_count(a, b):
        c = (a + b) % d
        return [x + y - z for x, y, z in zip(numerators[a], numerators[b], numerators[c])]

    # All admissible binary generators have weight one. Take differences
    # from a fixed generator, then keep one coordinate from each pair.
    anchor = column_count(1, 1)
    rows = []
    for a in range(1, d):
        for b in range(a, d):
            if (a + b) % d:
                delta = [x - y for x, y in zip(column_count(a, b), anchor)]
                assert all(x % d == 0 for x in delta)
                rows.append([x // d for x in delta])
    h = abs(hermite_normal_form(Matrix(rows).T).det())

    # Compare with the determinant of multiplication by projected theta
    # on the quotient by 1+c. This computation uses no binary generators.
    b = math.gcd(d, gen - 1)
    cols = [[x - y for x, y in zip(numerators[u], numerators[d-u])] for u in reps]
    det = abs(Matrix(cols).det())
    assert 2 * b * det == h * (2 * d)**r
    if expected is not None:
        assert h == expected
    print(f"d={d:2d}  f={f:2d}  r={r:2d}  lattice index={int(h):>4}  bound={2*d*h}")


def product_mod_cyclotomic(a, b, ell):
    # Convolution modulo X^d - 1, followed by reduction in Z[X]/Phi_d(X).
    d = len(a)
    c = [0] * d
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[(i+j) % d] += x*y
    step = d // ell
    for j in range(step):
        high = c[j + d - step]
        for i in range(ell):
            c[j + i * step] -= high
    return c


def check_jacobi(ell, n, p, expected):
    d = ell**n
    assert n >= 2 and isprime(ell) and isprime(p) and (p-1) % d == 0
    # Identify the dth roots of unity modulo p by one root of exact order d.
    z = next(pow(x, (p-1)//d, p) for x in range(2, p)
             if pow(x, (p-1)//ell, p) != 1)
    residues = {pow(z, i, p): i for i in range(d)}
    labels = [None] + [residues[pow(x, (p-1)//d, p)] for x in range(1, p)]
    one = [1] + [0] * (d-1)
    prod = one
    a = 1
    # Direct integer counts, no multiplicative formula for Gauss sums.
    for i in range(1, ell):
        b = 1 + i * (d//ell)
        assert a and b and (a + b) % d
        jac = [0] * d
        for x in range(2, p):
            jac[(a * labels[x] + b * labels[(1-x) % p]) % d] -= 1
        prod = product_mod_cyclotomic(prod, jac, ell)
        a = (a + b) % d
    assert a == ell
    order = next(t for t in range(1, d//ell+1)
                 if pow(ell, ((p-1)//(d//ell))*t, p) == 1)
    predicted = [0] * d
    e = (-ell * labels[ell]) % d
    predicted[e] = p**((ell-1)//2)
    assert product_mod_cyclotomic(predicted, one, ell) == prod
    assert d // math.gcd(e, d) == order == expected
    print(f"d={d:2d}  p={p:5d}  signed product / p^{(ell-1)//2} = zeta_{d}^{e}  order={order}")


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for args in [(3,2,1,1), (3,2,4,1), (5,2,1,1), (5,2,6,1), (3,3,1,1),
                 (3,3,10,1), (3,3,4,1), (23,1,1,3), (23,1,2,3),
                 (31,1,1,9), (31,1,2), (31,1,7,3),
                 (7,2,1,43), (7,2,8), (7,2,18), (7,2,2)]:
        check_lattice(*args)
    for args in [(3,2,19,3), (3,2,73,1), (3,3,109,9), (3,3,271,1),
                 (3,3,757,3), (5,2,101,5), (5,2,251,1),
                 (7,2,197,7), (7,2,15877,1)]:
        check_jacobi(*args)
