"""Exact finite inputs to the Picard-curve descent and the local integrals."""
from itertools import product
import sympy as sp


# A pair (a,b) is a+b*w in Z[w], w^2+w+1=0.
def mul(x,y):
    a,b = x
    c,d = y
    return a*c-b*d, a*d+b*c-b*d


def sub(x,y):
    return x[0]-y[0], x[1]-y[1]


def unit(x):
    """Remove all powers of pi=1-w. Return valuation and unit."""
    a,b = x
    assert x != (0,0)
    valuation = 0
    while (a+b)%3 == 0:
        a,b = (2*a-b)//3, (a+b)//3
        valuation += 1
    return valuation, (a,b)


def projection(x):
    """After removing pi powers and a sixth root of unity, read (unit-1)/3 mod 3."""
    _, u = unit(x)
    for root in [(1,0), (0,1), (-1,-1), (-1,0), (0,-1), (1,1)]:
        a,b = mul(u,root)
        if (a-1)%3 == b%3 == 0:
            return ((a-1)//3 % 3, b//3 % 3)
    raise ValueError("Unrecognized unit")


def check_local():
    roots = [(0,0),(1,0),(0,1),(-1,-1)]
    # Sixth roots account for all units modulo 3. Their cubes are signs.
    sixth = roots[1:] + [(-a,-b) for a,b in roots[1:]]
    assert len({(a%3,b%3) for a,b in sixth}) == 6
    for a,b in product(range(9), repeat=2):
        if (a+b)%3:
            u = (a,b)
            assert tuple(t%9 for t in mul(u,mul(u,u))) in [(1,0),(8,0)]
    rows = []
    for x in [(-3,0),(3,-20)]:
        factors = [sub(x,e) for e in roots]
        value = (1,0)
        for factor in factors:
            value = mul(value, factor)
        assert all(t%3 == 0 for t in value)
        rhs = tuple(t//3 for t in value)
        v, u = unit(rhs)
        assert v%3 == 0 and tuple(t%9 for t in u) in [(1,0),(8,0)]
        row = [entry for f in factors for entry in projection(f)]
        print("Input",x,"RHS valuation",v,"stripped unit",u,"projection",row)
        rows.append(row)
    assert rows == [[0,0,1,0,2,2,0,1], [1,2,0,2,1,2,1,0]]
    assert (rows[0][0]*rows[1][2]-rows[0][2]*rows[1][0])%3 != 0


def check_geometry():
    x,y,u,a,t,h = sp.symbols("x y u a t h")
    F = 9*u**4-30*u**3+27*u**2-9*u+1+a**9
    X,Y = a**3/(3*u-1), -a*u/(3*u-1)
    assert sp.cancel((X**4-X-3*Y**3)*(3*u-1)**4 - a**3*F) == 0
    assert sp.cancel(X/Y+a**2/u) == 0
    g = x**3+6*x**2+9*x+8
    eq = (x**4-x)*(x+3)**3 - 3*(2*(x+1))**3
    assert sp.expand(eq-g*(x**4+3*x**3-9*x-3)) == 0
    assert g.subs(x,-3) != 0 and sp.discriminant(g,x) != 0
    assert sp.resultant(g, (x+3)*y-2*(x+1), x) == -8*(y**3-6*y**2+6*y-4)
    assert sp.Poly(g,x,modulus=2) == sp.Poly(x*(x+1)**2,x,modulus=2)
    # At the branch points the first correction to x is c*y^3.
    for r,c in [(0,-3),(1,1)]:
        value = r+c*y**3
        assert sp.expand(value**4-value-3*y**3).coeff(y,3) == 0
        derivative = 9/(4*value**3-1)
        assert sp.series(derivative,y,0,6).removeO() == (-9 if r==0 else 3-12*y**3)
    # At infinity X = 3*h/t^3, Y = X/t.
    xinf = 3*h/t**3
    assert sp.cancel((xinf**4-xinf-3*(xinf/t)**3)*t**12/(81*h) -
                     (h**2*(h-1)-t**9/27)) == 0
    print("Folded map, divisor and local series identities passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    check_local()
    check_geometry()
