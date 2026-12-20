"""Exact certificates for exponents 14, 15 and 21. Run with Python 3 and SymPy."""
from functools import lru_cache
from itertools import product
import sympy as s

X, Y, Z, T, m = s.symbols("X Y Z T m")
F = X**5 + Y**5 + Z**5
B = (m*(X+Y)-Z)**3 + 27*m**2*X*Y*Z


def substitution_tests():
    for k, d, rows, det in [(2, 1, [0,1,2], -2), (3, 1, [0,1,3], -3),
                            (3, 2, [0,1,2,3,4,6], 81)]:
        images = [s.Poly(T**(k*i)*(1-T)**(k*j), T)
                  for i in range(d+1) for j in range(d+1-i)]
        assert s.Matrix([[f.nth(r) for f in images] for r in rows]).det() == det
    assert s.expand(B.subs({X:T**3, Y:(1-T)**3, Z:m})) == 0
    for n in [15, 21]:
        assert s.rem(T**n+(1-T)**n+2, T**2-T+1, T) == 0
    for e, f in product([1,-1], repeat=2):
        v = s.rem(e*T+f*T**2, T**2+T+1, T)
        assert (v.has(T) if e != f else v == -e)


def swap(f):
    return f.xreplace({X:Y, Y:X})


@lru_cache(None)
def basis(d, i, j, invariant):
    """Return plane sections for a divisor of degree d with residual orders i,j,h."""
    h = (-d-i-j) % 5
    n = (d+i+j+h)//5
    mons = [X**u*Y**v*Z**(n-u-v) for u in range(min(n,4)+1) for v in range(n-u+1)]
    rows = []
    for local, r in zip([(T,-1,1), (-1,T,1), (-1,1,T)], (i,j,h)):
        polys = [s.Poly(f.subs(dict(zip((X,Y,Z),local)), simultaneous=True), T)
                 for f in mons]
        rows.extend([[P.nth(v) for P in polys] for v in range(r)])
    if invariant:
        assert i == j
        sign = (-1)**(n+h)
        constraints = [s.Poly(f-sign*swap(f), X,Y,Z) for f in mons]
        rows.extend([[P.coeff_monomial(g) for P in constraints] for g in mons])
    mat = s.Matrix(rows) if rows else s.zeros(0,len(mons))
    forms = [s.expand(sum(w*f for w,f in zip(v,mons))) for v in mat.nullspace()]
    return forms, h, n


def reduce_form(f):
    return s.rem(f, F, X).expand()


def columns(forms):
    polys = [s.Poly(f, X,Y,Z) for f in forms]
    mons = sorted(set.union(*(set(z.monoms()) for z in polys)))
    return s.Matrix([[p.coeff_monomial(v) for p in polys] for v in mons])


def test_fifteen():
    c = m**3-24*m**2+3*m+1
    expected = {(2,1,1):c, (4,1,1):1, (4,2,2):1,
                (6,1,1):c, (6,2,2):2*m**3-24*m**2-1,
                (6,3,3):(m+1)**2*(2*m-1), (7,1,4):1, (7,2,3):m+1}
    seen = set()
    for d, i, j in product((2,4,6,7), range(5), range(5)):
        fixed = d != 7
        if (fixed and i != j) or (not fixed and ((i+j)%5 or i>j)):
            continue
        U,h,n = basis(d,i,j,fixed)
        V,l,t = basis(14-d,-i%5,-j%5,fixed)
        assert (h+l) % 5 == 1
        if not U or not V or 3*n<d or 3*t<14-d:
            continue
        L = (Y+Z)**int(i!=0)*(X+Z)**int(j!=0)*(X+Y)**((h+l-1)//5)
        assert s.Poly(L,X,Y,Z).total_degree()+3 == n+t
        if fixed:
            products = [reduce_form(f*g) for f in U for g in V]
        else:
            assert h == l and n == t
            products = [reduce_form(f*swap(g)+g*swap(f))
                        for a,f in enumerate(U) for g in U[a:]]
        mat = columns(products+[reduce_form(B*L)])
        residuals = [s.expand(v.dot(mat[:,-1])) for v in mat[:,:-1].T.nullspace()]
        g = s.Poly(s.gcd_list(residuals), m, domain=s.QQ)
        assert not g.is_zero and g.monic() == s.Poly(expected[d,i,j],m,domain=s.QQ).monic()
        # Direct rational root test after substituting m = a^3.
        p = s.Poly(g.as_expr().subs(m,T**3),T).clear_denoms(convert=True)[1]
        assert set(s.polys.polytools.ground_roots(p)) <= {-1,0,1}
        seen.add((d,i,j))
    assert seen == set(expected)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    substitution_tests()
    test_fifteen()
    print("All substitution tests and all 18 divisor cases for exponent 15 passed.")
