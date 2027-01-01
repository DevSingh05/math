"""Independent rational checks of the first-hit ceiling at R = Phi(-4)."""
from fractions import Fraction as Q
from math import factorial

if not __debug__:
    raise RuntimeError("Enable Python assertions.")

# Machin's identity for pi, then the series for twice atanh(1/3).
def atan(q, n):
    return sum((-1)**j*q**(2*j+1)/(2*j+1) for j in range(n+1))

pi_lo = 16*atan(Q(1,5),5)-4*atan(Q(1,239),4)
pi_hi = 16*atan(Q(1,5),4)-4*atan(Q(1,239),5)
f_lo, f_hi = Q('.398'), Q('.399')
assert 2*pi_hi*f_lo**2 < 1 < 2*pi_lo*f_hi**2
s = sum(Q(2, (2*j+1)*3**(2*j+1)) for j in range(5))
assert Q('.693') < s < s+Q(9,8)*Q(2,11*3**11) < Q('.700')

# Signed Taylor bounds after shrinking the argument.
def decay(x, order=14):
    x = Q(x)
    assert 0 < x <= 32
    return sum((-x/64)**j/factorial(j) for j in range(order+1))**64

R_lo, R_hi = Q('.00003'), Q('.000032')
assert R_lo < f_lo*decay(8,15)*Q(4,17)
assert f_hi*decay(8)*(Q(1,4)-Q(1,4**3)+Q(3,4**5)) < R_hi
# Curvature of h4, p enclosure and lambda enclosure.
p0, p1 = Q('.245'), Q('.247')
assert Q(1,8) < Q('.693')*p0*(1-p0) < Q('.7')*Q(3,16) < Q(1,7)
assert 8*(Q(1,4)-p1)**2 / 2 < 2*R_lo < 2*R_hi < 7*(Q(1,4)-p0)**2 / 2
assert Q(1,50) < 7*(Q(1,4)-p1) < 8*(Q(1,4)-p0) <= Q(1,25)
assert 1+p1/(25*R_lo) < 400
assert p1+50*R_hi < Q('.26')

# Case 0 < b <= 1.
assert 50*f_hi*decay(Q(9,2))/3 < p0*(1-decay(4))
# Case b > 1, beta <= .25. Use 50*h4(.02)<87.
g1 = decay(Q(9,2))
assert Q(1,4)+401*R_hi*g1 < Q('.2502')
assert 50*Q(150,49)**49 < 2**87
assert g1*Q('.26') < Q('.02')
# Case beta > .25. If c <= 10^-6 the conditional mean is below 3*10^-6.
assert f_hi*decay(Q(1,2)) < Q(1,4)
g3 = decay(Q(33,2))
assert g3 < Q('7e-8') and g3*Q('.26') < Q('1e-6')
assert 401*R_hi*g3 < Q('1e-9')
assert Q('.7')*Q('1e-9') < 2*Q('.00002')**2
z0, q = Q('.49998'), Q('3e-6')
assert z0*q > Q('1e-6')
assert 2**19*q > 1 and 21*q < Q('.0001')

def exponent(beta, delta, quadratic):
    assert z0*(1-Q('.0001')) > beta+Q('1e-9')
    assert delta*f_lo*(1-delta**2/2) > Q(1,2)-beta
    a = 12-delta
    # Integrate e^(-a u) times 1 or the upper polynomial 1-u^2+u^4/2.
    integral = 1/a
    if quadratic:
        integral += -2/a**3+12/a**5
    return f_hi*decay(32-8*delta)*integral/(beta-R_hi)

original = exponent(Q('.49'),Q('.026'),False)
simple = exponent(Q('.4999'),Q('.00026'),False)
refined = exponent(Q('.4999'),Q('.00026'),True)
assert original < Q('1.060415e-15') < Q('1.07e-15')
assert simple < Q('8.442e-16')
assert refined < Q('8.33e-16')
eta = Q('1.225e-15')
# 1/(1-eta) - e^r > eta-r for 0<r<eta.
assert p0*(eta-Q('8.33e-16'))/32 == Q('3.00125e-18')
for label, x in [('Original',original),('Closer cutoff',simple),('Quadratic retained',refined)]:
    print(label, 'upper exponent in units of 1e-24 rounded up', -((-x*10**24)//1))
print('For eta = 1.225e-15 the gain over every first-hit payoff in Theorems 191 and 193 exceeds 3.00125e-18.')
