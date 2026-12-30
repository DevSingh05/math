"""Exact identities for the rational image of the second-moment map.
Run with Python 3 and SymPy 1.14. No floating point values enter the tests.
"""
from sympy import I, Poly, Rational, cancel, diff, sqrt, symbols

k, r, u, c, z, w, h, v = symbols("k r u c z w h v")
D = 1 - 2*r*u + r**2
H = ((k+2)*u-2*r)*D - k**2*(u-r)


def same(a, b):
    assert cancel(a-b) == 0


def F(z):
    return z**2 + 2*(r-z)**2/k - k*z*(z-r)/(1-r*z)


def circle(expr):
    num, den = cancel(expr).as_numer_denom()
    assert den != 0
    return Poly(num, v, domain='EX').rem(Poly(v**2+c**2-1, v, domain='EX')).as_expr()


# The divided difference and the real and imaginary parts on h = c + i v.
A = ((k+2)*(z+w)-4*r)*(1-r*z)*(1-r*w)-k**2*(z+w-r*(1+z*w))
same((F(z)-F(w))*k*(1-r*z)*(1-r*w)/(z-w), A)
L = ((k+2)*u-2*r/h)*(1-2*r*u*h+r*r*h*h)-k**2*(u-r*(h+1/h)/2)
same(2*h*L, ((k+2)*2*u*h-4*r)*(1-2*r*u*h+r*r*h*h)-k**2*(2*u*h-r*(1+h*h)))
R = (k+2)*u*(1-2*r*u*c+r*r*(2*c*c-1))-2*r*((1+r*r)*c-2*r*u)-k*k*(u-r*c)
E = 1-r*r-(k+2)*u*(u-r*c)
same(circle(L.subs(h,c+I*v)-R-2*I*r*v*E), 0)
same(u*R-(k-2)*(1-r*r)*(u*u-1), (2*c*r*u+k-2)*E)
print("The two equations of a crossing exclude nonconjugate parameters.")

X = 2*u*u-1+(2/k-k/D)*(2*u*u-1-2*r*u+r*r)
same(circle((F(u+I*v)-X-2*I*v*H/(k*D)).subs(u,c)), 0)
same(k*D*((u-r)*X-r*(1-r*u)), (2*u*u-1-2*r*u+r*r)*H)
J = k+1+r*r-(k+2)*r*u
same(k**2*D**2*diff(X,u), 4*J*((k-2)*(u-r)*D+H))
print("Real crossing value and derivative verified.")

fix = {k:4, r:Rational(1,2)}
xi = (sqrt(97)-5)/8
extreme = (2*sqrt(3)-1)/4
same(H.subs(fix).subs(u,xi), 0)
same(X.subs(fix).subs(u,xi), (23+3*sqrt(97))/16)
same(diff(X.subs(fix),u), 3*(4*u-7)*(16*u*u+8*u-11)/(2*(4*u-5)**2))
same(X.subs(fix).subs(u,extreme), Rational(11,16)+3*sqrt(3)/2)
test = Rational(657,200)
assert ((16*test-23)/3)**2 > 97
assert (2*(test-Rational(11,16))/3)**2 < 3
print("The five-point separating value lies strictly in the gap.")
