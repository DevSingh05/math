"""Exact algebra checks for the Fermat-pencil note, using SymPy."""
from itertools import combinations
import sympy as sp


def check_conics():
    X, Y, Z, a, x = sp.symbols("X Y Z a x")
    lines = [X+Y+Z, -X+Y+Z, X-Y+Z, X+Y-Z]
    S = X**2 + Y**2 + Z**2
    F = X**4 + Y**4 + Z**4
    assert sp.expand(S**2 - sp.prod(lines) - 2*F) == 0
    for line in lines:
        z = sp.solve(line,Z)[0]
        assert sp.expand(F.subs(Z,z) - 2*(X**2 + Y**2 + z**2)**2/4) == 0
    conic = (a**2*(X+Y)-Z)**2 - 4*a**4*X*Y
    assert sp.expand(conic.subs({X:x**2,Y:(1-x)**2,Z:a**2})) == 0
    assert sp.det(sp.hessian(conic,(X,Y,Z))/2).factor() == -4*a**8
    for i in (1,2,3):
        j,k = [h for h in (1,2,3) if h != i]
        space = [lines[0]*lines[i],S,lines[j]*lines[k]]
        polys = [sp.Poly(t,X,Y,Z) for t in space+[conic]]
        terms = [X**2,Y**2,Z**2,X*Y,Y*Z,Z*X]
        matrix = sp.Matrix([[p.coeff_monomial(t) for t in terms] for p in polys])
        assert matrix[:3,:].rank() == 3
        # A nonzero monomial minor certifies independence for every nonzero a.
        minors = [sp.Poly(matrix[:,list(cols)].det(),a) for cols in combinations(range(6),4)]
        assert any(not f.is_zero and len(f.terms()) == 1 for f in minors)


def check_small_cases():
    x, u, a = sp.symbols("x u a")
    folded = (1-2*u)**3 - 3*u**2*(1-2*u)
    assert sp.expand(folded.subs(u,x*(1-x)) - x**6 - (1-x)**6) == 0
    t = 2*u-1
    assert sp.cancel(t**3*((9*u/t)**2 - (-3*a**2/t)**3 - 27)
                     - 27*(folded+a**6)) == 0
    z = sp.Symbol("z")
    for i in (1,2):
        for sign1 in (-1,1):
            for sign2 in (-1,1):
                U, V = sign1*z**i, sign2*z**(3-i)
                assert sp.rem(U**4+V**4+1,z**2+z+1,z) == 0
                total = sp.rem(U+V,z**2+z+1,z)
                assert total.has(z) or total in (-1,1)


def check_nine():
    x, u, a, z = sp.symbols("x u a z")
    f = 9*u**4 - 30*u**3 + 27*u**2 - 9*u + 1 + a**9
    assert sp.expand(f.subs(u,x*(1-x)) - x**9 - (1-x)**9 - a**9) == 0
    translated = sp.expand(f.subs(u,x+sp.Rational(5,6))/9)
    t = z/3
    total = t**2 - sp.Rational(7,6)
    diff = -sp.Rational(17,27)/t
    product = (x**2+t*x+(total-diff)/2)*(x**2-t*x+(total+diff)/2)
    resolvent = (z**3-3*z**2-6*z+17)*(z**3+3*z**2-6*z-17)
    assert sp.cancel(324*z**2*(translated-product) - (36*z**2*a**9-resolvent)) == 0
    v = sp.Symbol("v")
    A = u**3-3*u**2*v-6*u*v**2+17*v**3
    B = u**3+3*u**2*v-6*u*v**2-17*v**3
    G = u**3-9*u**2*v+24*u*v**2-19*v**3
    H = u**2-5*u*v+7*v**2
    assert sp.expand(A**2+3*G**2-4*H**3) == 0
    assert sp.expand(A-G-6*v*(u-2*v)*(u-3*v)) == 0
    assert sp.expand(A+G-2*(u**3-6*u**2*v+9*u*v**2-v**3)) == 0
    assert all((j**3-6*j**2+9*j-1) != 0 for j in (-1,1))
    assert all(int(B.subs({u:j,v:1})) not in (1,-1) for j in (2,3))
    assert all((int(B.subs({u:j,v:1}))) not in {k**3 for k in range(-10,11)} for j in (2,3))
    for b in (0, 1):
        factors = sp.factor_list(f.subs(a,b),u,modulus=2)[1]
        assert sorted((sp.degree(g,u),e) for g,e in factors) == [(1,1),(3,1)]
    shifted = sp.expand(256*((1+z)/2)**9 + 256*((1-z)/2)**9 + 256*a**9)
    assert shifted.coeff(z,8) == 9 and shifted.subs(z,0) == 1 + 256*a**9
    v = sp.Symbol("v")
    assert sp.expand(((v-1)/2)**2 + (v-1)/2 - (4*a**3)**3 -
                     (v**2-1-256*a**9)/4) == 0


def check_critical_values():
    # Eliminate x from f(x)-T and f'(x) and check each critical multiplicity.
    x,T = sp.symbols("x T")
    for n in range(2,23):
        f = x**n+(1-x)**n
        disc = sp.discriminant(f-T,x)
        central = sp.Rational(1,2**(n-1))
        q, rem = sp.div(disc,T-central,T,domain=sp.QQ)
        assert rem == 0 and q.subs(T,central) != 0
        factors = sp.factor_list(q,T)[1]
        assert all(e == 2 for _,e in factors)
        assert sum(sp.degree(g,T) for g,_ in factors) == n//2-1
        assert disc.subs(T,0) != 0


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    check_conics()
    check_small_cases()
    check_nine()
    check_critical_values()
    print("Conic, sextic, ninth-power, root-of-unity and discriminant checks passed.")
