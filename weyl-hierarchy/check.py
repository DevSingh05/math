"""Small exact checks for the Weyl coordinates and control estimates.

The Gaussian integer grid uses pairs of Python integers. The variable h
in the weight test uses rational numbers. No PDE solution is computed.
"""
from fractions import Fraction as Q
from itertools import product, permutations
from math import prod


class G:
    """Gaussian integers with the few ring operations used below."""

    def __init__(self, x=0, y=0):
        self.x, self.y = x, y

    @staticmethod
    def coerce(z):
        return z if isinstance(z, G) else G(z)

    def __add__(self, z):
        z = G.coerce(z)
        return G(self.x+z.x, self.y+z.y)

    __radd__ = __add__

    def __neg__(self):
        return G(-self.x, -self.y)

    def __sub__(self, z):
        return self + (-z)

    def __rsub__(self, z):
        return z + (-self)

    def __mul__(self, z):
        z = G.coerce(z)
        return G(self.x*z.x - self.y*z.y, self.x*z.y + self.y*z.x)

    __rmul__ = __mul__

    def __pow__(self, n):
        return prod([self]*n, start=G(1))

    def __eq__(self, z):
        z = G.coerce(z)
        return self.x == z.x and self.y == z.y


I = G(0, 1)


def dot(x, y):
    return sum(u*v for u, v in zip(x, y))


def cross(x, y):
    return tuple(x[(i+1)%3]*y[(i+2)%3]-x[(i+2)%3]*y[(i+1)%3] for i in range(3))


def determinant(m):
    a = range(len(m))
    def term(p):
        s = sum(p[i] > p[j] for i in a for j in a if i < j)
        return (-1)**s * prod(m[i][p[i]] for i in a)
    return sum(term(p) for p in permutations(a))


def matrix(w):
    p, b, e = (1,I,0), (1,-I,0), (0,0,1)
    # Multiply the vector polynomial by its transpose coefficient by coefficient.
    v = (p, tuple(-2*x for x in e), tuple(-x for x in b))
    return [[sum(w[i+j]*v[i][r]*v[j][s] for i,j in product(range(3),repeat=2))
             for s in range(3)] for r in range(3)]


def invariants(w):
    a,b,c,d,e = w
    return a*e-4*b*d+3*c**2, a*c*e+2*b*c*d-c**3-a*d**2-e*b**2


def polynomials():
    count = 0
    for x in product((G(), G(1), G(-1), I), repeat=5):
        w = matrix(x)
        assert sum(w[j][j] for j in range(3)) == 0
        assert all(w[i][j] == w[j][i] for i,j in product(range(3),repeat=2))
        a,b = invariants(x)
        assert sum(w[i][j]*w[j][i] for i,j in product(range(3),repeat=2)) == 8*a
        assert determinant(w) == -16*b
        for h in (G(), I, G(1,2), G(-2)):
            z = tuple(h**j*x[j] for j in range(5))
            assert invariants(z) == (h**4*a, h**6*b)
        count += 1
    return count


def polarizations():
    count = 0
    for x,y in product(range(-7,8), repeat=2):
        z = G(x,y)
        m = (1-z**2, I*(1+z**2), -2*z)
        u = 1+x*x+y*y
        n = (2*x,2*y,2-u)
        assert dot(n,n)==u*u and dot(n,m)==dot(m,m)==0
        assert cross(n,m)==tuple(-I*u*a for a in m)
        assert matrix([z**j for j in range(5)]) == [[a*b for b in m] for a in m]
        count += 1
    return count


def widths():
    slopes = [Q(i,32) for i in (-2,-1,0,1,2)]
    v = prod(y-x for x in slopes for y in slopes if x<y)
    for p in range(24):
        h = Q(1, 2**p)
        t = h*h
        cols = [[(h*z)**j for z in slopes] for j in range(5)]
        assert determinant(cols) == h**10*v != 0
        assert determinant([[c/h**j for c in row] for j,row in enumerate(cols)]) == v
        for k in range(9):
            a = k+40
            assert t**k*t**(2*(a-k-12))/t**2/t**(a-3) == t**(a-k-23)
            assert t**(5-2*a)*t == t**(2*(3-a))
    assert determinant([[z**j for z in slopes[:4]+[slopes[0]]] for j in range(5)]) == 0
    return 24


def compare():
    count = 0
    for s in range(5):
        for j in range(1,5):
            target = min(s+1,j)
            assert 1+min(s,j-1) >= target
            for i in range(max(0,j-2),5):
                assert 2+min(s,i) >= target
                count += 1
    # A two-index jump in the differentiated term would lose the estimate.
    assert 1+min(3,2) < 4
    for k in range(12):
        for i,j,l in product(range(5), range(5), range(k+1)):
            if abs(j-i) <= l:
                assert 2*(k-l)-i <= 2*k-j
                count += 1
    return count


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions for this check.")
    print(polynomials(), "matrix coefficient tuples")
    print(polarizations(), "stereographic directions")
    print(widths(), "distinct rational widths plus a repeated-slope failure")
    print(compare(), "connection and derivative comparisons")
