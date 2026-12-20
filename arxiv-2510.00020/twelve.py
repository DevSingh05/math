"""Exact elimination certificates for the exponent-twelve argument."""
import sympy as sp


def check_quadratic():
    u, m, h, x = sp.symbols("u m h x")
    r = 1-3*u
    f = (r**2-2*u**3)**2-2*u**6+m**4
    assert sp.expand(f.subs(u,x*(1-x))-x**12-(1-x)**12-m**4) == 0
    assert sp.expand(4**6 * f.subs(u,sp.Rational(1,4))/2) == 1+2048*m**4
    Q = r**2-m**2
    S = r**2+m**2-2*u**3
    c = m**3-24*m**2+3*m+1
    d = m**3+24*m**2+3*m-1
    P = m**20-1006734*m**16-7682623*m**12+378283*m**8+1013*m**4-1
    assert sp.expand(sp.resultant(f,Q,u) - 4*c**2*d**2) == 0
    R = sp.resultant(f,S-h*Q,u)
    disc = sp.discriminant(R,h)
    expected = -223332706546700204095045632*m**24*(729*m**4+4097)**2*c**10*d**10*P
    assert sp.expand(disc-expected) == 0
    for polynomial in (c,d,P):
        assert sp.LC(polynomial,m) == 1 and abs(polynomial.subs(m,0)) == 1


def check_cubic():
    r, z, D, m = sp.symbols("r z D m")
    u, v, w, t, b, h = variables = sp.symbols("u v w t b h")
    S = r**2+z**2-2*D
    B = (m*r-z)**3+27*m*m*D*z
    x = sp.Symbol("x")
    assert sp.expand(B.subs({r:x**3+(1-x)**3,z:m,D:x**3*(1-x)**3})) == 0
    for e in (1,-1):
        L = r+e*z
        M = (r-e*z)*(z*z-r*r+4*D)
        form = L*(u*r*r+v*r*z+w*z*z)+S*(t*r+b*z)+h*M
        eqs = sp.Poly(form-B,r,z,D).coeffs()
        mat, rhs = sp.linear_eq_to_matrix(eqs, variables)
        assert mat.shape == (6,6) and mat.det() != 0
        values = dict(zip(variables,mat.inv()*rhs))
        assert sp.expand(form.subs(values)-B) == 0
        matrix = sp.Matrix([[2*u,v,t],[v,2*w,b],[t,b,2*h]]).subs(values)
        q = (m**7-26*e*m**6-2703*m**5+1613*e*m**4-7*m**3
             -84*e*m**2+m+e)
        assert sp.expand(8*matrix.det()-(m+e)**2*q) == 0
        assert sp.LC(q,m) == 1 and abs(q.subs(m,0)) == 1


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    check_quadratic()
    check_cubic()
    print("Exponent 12: folded norm, conic resultant, discriminant and both matrix tests passed.")
