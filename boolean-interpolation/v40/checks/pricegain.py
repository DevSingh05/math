"""Independent rational checks for the price estimate and its inherited margins."""

from fractions import Fraction as F
from functools import lru_cache
from math import isqrt

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def atan_pair(n):
    a = sum(F((-1)**j, (2*j+1)*n**(2*j+1)) for j in range(50))
    return a, a+F(1, 101*n**101)


def truncate_bounds(a, b):
    scale = 10**35
    return (a*scale//1)/F(scale), -(-b*scale//1)/F(scale)


al, ah = atan_pair(5)
bl, bh = atan_pair(239)
phi0 = F("0.39894228040143267793994605993438186847585")
phi1 = phi0+F("1e-41")
assert 2*(16*ah-4*bl)*phi0**2 < 1 < 2*(16*al-4*bh)*phi1**2


@lru_cache(None)
def tail(x):
    """Bounds for Phi(-x) from integrated alternating Taylor sums."""
    x = F(x)
    assert 0 < x <= 8
    terms = 180 if x > 4 else 90
    total = term = x
    for i in range(1, terms+1):
        term *= -x*x/(2*i)
        total += term/(2*i+1)
    prev = total-term/(2*terms+1)
    assert 0 < prev < total
    return truncate_bounds(F(1, 2)-phi1*total, F(1, 2)-phi0*prev)


def log_pair(x):
    x = F(x)
    assert 1 < x <= 2
    y = (x-1)/(x+1)
    val = 2*sum(y**(2*j+1)/(2*j+1) for j in range(50))
    return truncate_bounds(val, val+2*y**101/(101*(1-y*y)))


ln2, ln2_hi = log_pair(2)


def lg_pair(x):
    lo, hi = log_pair(x)
    return lo/ln2_hi, hi/ln2


def exp_lower(x):
    assert x > 0
    term = total = F(1)
    for i in range(1, 141):
        term *= x/i
        total += term
    return total


R, Rh = tail(4)
p0, p1 = F(".24594969"), F(".24594970")
D, Dh = lg_pair((1-p1)/(3*p1))[0], lg_pair((1-p0)/(3*p0))[1]
z, zh = lg_pair(4*(1-p1)/3)[0], lg_pair(4*(1-p0)/3)[1]
assert lg_pair(4*(1-p0)/3)[0] - 2*Rh > p0*Dh
assert lg_pair(4*(1-p1)/3)[1] - 2*R < p1*D
k, kh = z-2*Rh, zh-2*R
assert F("1e-5") < R < Rh < F("1e-4")
assert F(".03") < D < Dh < 1 and F(".0011") < z < 1
assert 0 < k < kh < 1
hl, hh = F(".172547"), F(".172549")
dl, dh = tail(4-hl)[0]-Rh, tail(4-hh)[1]-R
lam, lamh = F("1e-12"), F("1.2e-12")
mu, cap, eps = F("2e-5"), F("4e-14"), F("2e-9")
Q, Qh = k/dh, kh/dl
assert dl > F("1e-5")
assert 233 < Q and Qh*(1+lamh*Rh/k) < 234
assert F("1e-4") < D/234 < Dh/233 < F("2e-4")
assert lamh/233 < F("6e-15")
tl, th = tail("3.997")
assert cap < eps < tl and Rh < tl
Jt = Q*(tail(F("3.997")-hl)[0]-th)
assert Jt > max(zh, kh+224*(th-R))
assert tail(2)[0] > F(".02") and Q*(F(".02")-tail(2+hl)[1]) > zh
print("Lower chord, site costs and prices verified")

# W(2x) = k [k + 224 (F(x)-R)] / [k + 224 (Phi(-1.5)-R)].
for x, y, ceiling in [(2*R, "3.84", ".0056"), (F(".0025"), "2.81", ".00042"),
                      (F(".06"), "1.555", "5e-6"), (F(".205"), ".825", "4.9e-7")]:
    assert tail(y)[1] < x
    f = tail(F("5.5")-F(y))[1]
    assert 0 < kh*(kh+224*(f-R))/(k+224*(tail("1.5")[0]-Rh)) < F(ceiling)
assert z-4*Rh > F(".0056")+mu and z-F(".005") > F(".00042")+mu
assert F(".354")**2 > F(1, 8)
assert F(".02")*(lg_pair(4/F("3.354"))[0]-F(".12")) > F(".00042")+mu
assert F(".003")*(lg_pair(4/(3+F(1, 1024)))[0]-F(".41")) > F(".0000137")
slope = (F("5e-6")-F("4.9e-7"))/F(".29")
assert slope < F(".00002") and F(".003")-lamh-slope > F(".002")
assert F("5e-6")+F(".12")*slope < F(".000007")
assert F(".0000437")-F(".000007")-mu > F("2.3e-6")
assert F(".14")*mu-F("4.9e-7") > F("2.3e-6")
print("Complementary chord and summation by parts verified")

# G(eps) - G(cap) and the mixed dimension bounds.
assert tail("5.9")[1] < eps and tail("7.45")[0] > cap
assert tail(8-2*hl-F("7.45"))[0]-tail(8-2*hh-F("5.9"))[1] > F(".32")
assert tail(".26")[1] < F(".4") and tail(".13")[1] < F(".45")
assert tail("6.61")[1] < eps/100
u = tail(F(".26")-hl)[0]
pair = 1-tail(8-2*hh-F(".13"))[1]
extra = 1-tail(8-2*hh-F("6.61"))[1]
assert u > F(".45") and u+pair > F("1.2") and u+pair+extra > F("2.30")
assert (1+1/u)/(2*F(".4")) < 5 and (1+1/u)*eps/200 < F(".01")
assert 233-lamh-5*mu > 1 and 8*10**7*mu-234 > 1
assert lam*R/kh > F("1e-18") and F(".48")*lam > F("1e-18")
assert z-lamh/2-mu > F(".001") and 233*(F(".01")-cap)-mu > 1
assert D*F("1e-8")/2-234*cap > F("1e-11")
assert 10**8 < 2**27 and 1/ln2 < 2
assert D/2-234*cap/F("1e-8") > 29*F(".0005") and F(".0005")*F(".04") == mu
assert F(".0005") > 10*mu
assert ln2_hi*F(".01")/2 < F(".059")**2
assert F(".441")*(1-F("22e-6")) > F(".44")
print("Mixed ranks, capped thresholds and all pointwise slack classes verified")

# Inverse entropy curvature and the two derivative bounds for the Gaussian.
c = 8-hh
assert tail(".16")[1] < F(".439") and tail(c-F(".16"))[1] < cap
assert 1/exp_lower(c*c/2-c*F(".16")) < F("2e-13")
assert (8-hl)/(phi0*(1-F(".16")**2/2)) < 21
assert 21*F("2e-13") < F("5e-12")
assert 10**6 < 2**20 and 20**3*F("1e-6") == F(".008")
assert ln2_hi*F(".008") < 1 and 4/ln2_hi > 4
assert 2*(F("5e-12")+F("1e-5")) < min(F("1e-4"), 2-F("1e-5"))
assert F("1e-5")/2 > F("1e-6")
print("Curvature in (q,e) verified")


# Additional slack on D. The last check uses W(.005) on [.005,.12].
assert F(".031") < D < Dh < F(".032")
assert R > F(".0000316") and (dh+Rh)/R < F("2.1")
assert kh < F(".008") and k > F(".007")
for x, ceiling in [(2*Rh,F(".0056")), (F(".0025"),F(".00042"))]:
    assert z-2*x > F(".97")*ceiling+mu+F(".03")*kh+F(".032")*x
assert F(".02")*(lg_pair(4/F("3.354"))[0]-F(".12")) > (
    F(".97")*F(".00042")+mu+F(".03")*kh+F(".06")*F(".032"))
assert k > 224*Rh
print("Two simultaneous lower bounds on the chord slack verified")

# Charges normalized by u*sigma, except for the mass and mean estimates.
U = F("2e-25")
budget = F(".032")
assert budget/F("2.3e-6") < 14000 and budget*100 < 4
assert (35*budget + 14000*kh)/224 < F(".51")
assert 233-lamh-5*mu > 200 and 8*10**7*mu-234 > 200
assert budget/(lam*R*Q/kh) < F("4e10")
assert 1-(F("4e10")+1)*U/dl > F(".99")
assert budget/lam < F("4e10")
assert budget/F("1e-11") < F("4e9")
assert 233*(F(".01")-cap)-mu > F(".01")
assert 2000*budget < 65
assert 1+2*4+2*14000+F("4e10")+F("4e9")+2*F("4e10") < F("2e11")
jmin = F("6e-5")
assert 2*(F(".99")*R-F("2e11")*U) > jmin
assert budget/200 < F(".001")
assert 65+1+F(".06")*14000 < 910
assert tail("1.56")[1] < F(".06") and phi0/exp_lower(F("1.56")**2/2)<F(".13")
assert phi0*(1-F(".16")**2/2)>F(1,3)
assert tail(8-hh-F("1.56"))[1]<R
assert 1/exp_lower((8-hh)**2/2-(8-hh)*F("1.56"))<F("2e-8")
assert (1+F(".51"))*F("2.1")+F(".001")+F("2e-8")*910 < F("3.2")
assert 8-F(".16")-F(".204") > F("7.63")
assert F("7.83")+1/F("7.63")<8
assert 1-8*(4-hl-F("3.796"))>F(".74")
E = F("1.5e-20")
assert F("3.2")*U/jmin/F(".74")<E
assert F("3.2")+F(".001")<F("3.3")
square=F("3.3")*U/jmin
assert square<F("1.2e-20")<F("1.1e-10")**2
assert 1/(ln2*F(".44")*F(".56"))<8
assert F(".001")+budget+14000*Rh<2
assert F("6e-24")+F("1e-11")*F("1.1e-10")+4*square+2*U/jmin<F("6e-20")
assert (F(".5")-F("1e-12"))*(1-F(102,2**100))>F(".5")-F("1e-10")
assert square*10**6<F("1.1e-7")**2
assert F("1.1e-7")+F("1e-10")+F("4e9")*U/jmin<F("2e-7")
print("Price, support mass, individual shifts and three rank bounds verified")

@lru_cache(None)
def exp_pair(x):
    # Positive Taylor series with geometric remainder, rounded outwards.
    if x < 0:
        a, b = exp_pair(-x)
        return truncate_bounds(1/b,1/a)
    assert x <= 40
    scale = 10**55
    lo = hi = low_sum = high_sum = scale
    num, den = x.numerator, x.denominator
    for i in range(1,141):
        lo = lo*num//(den*i)
        hi = -(-hi*num//(den*i))
        low_sum += lo
        high_sum += hi
    remainder = F(hi)*x/(141-x)
    return truncate_bounds(F(low_sum,scale),(high_sum+remainder)/scale)


@lru_cache(None)
def density(x):
    a,b = exp_pair(-x*x/2)
    return truncate_bounds(phi0*a,phi1*b)


def sqrt_pair(x):
    scale = 10**10
    y = isqrt(x*scale**2//1)
    return F(y,scale),F(y+1,scale)


assert exp_pair(F("1.28"))[1] < 4
assert density(F("1.56"))[0]>F(".1") and exp_pair(F("12.48"))[1]<300000
assert 910+F(".06")*14000 < 1800
assert 3*8*4*F("2e-7")+8*10*300000*F("1800")*U/jmin<F(".001")
assert F("6e-20") < F("1e-19")
assert phi0/8*exp_lower(F(32)) > 1

# The negative selector variable t ranges from 1.9 to 5.
# The contribution for t above 5 is paid separately.
r,b = F(".08"), F(".90")
s2 = 1-r*r
sl, sh = sqrt_pair(s2)
a = sqrt_pair(r*r/b)[1]
l = sqrt_pair(1-r*r/b)[0]


@lru_cache(None)
def lower_A(x):
    # Lower Mills bound at an upper bound for the argument.
    assert 1 < x < 9
    return truncate_bounds(density(x)[0]*x/(1+x*x),1)[0]


@lru_cache(None)
def upper_B(q):
    # q = z + r*t. Complete the square below degree 4.
    y = (4-q+4*r*r)/r
    w = y/(sl if y >= 0 else sh)
    w = -(-w*10**7//1)/F(10**7)
    cdf = 1-tail(w)[0] if w > 0 else (tail(-w)[1] if w < 0 else F(".5"))
    main = F("1.001")*density(F(8))[1]/8*exp_pair(8*(4-q)/s2)[1]*cdf
    return truncate_bounds(0, main+F("1e-19"))[1]


z0,dz = F("3.797"), F(".002")
t0,dt = F("1.9"), F(".005")
assert z0+15*dz == F("3.827") and t0+620*dt == 5
A = B = F(0)
for j in range(15):
    left = z0+j*dz
    for i in range(620):
        t = t0+i*dt
        A += dz*dt*(t-t0)*density(t+dt)[0]*lower_A((left+dz+4+a*(t+dt))/l)
        B += dz*dt*(t+dt-t0)*density(t)[1]*upper_B(left+r*t)
    B += dz*(5-t0)*tail(5)[1]*upper_B(left+r*5)
print("A lower, B upper, difference:", float(A),float(B),float(A-B))
assert A-B > F("1.8e-20")
C = 4*b*(1-b)
assert 2*r*(2+10*15*dz)*E/C < F("1.6e-20")
assert (5-t0)*15*dz*E < F("1.4e-21")
assert F("1.8e-20")-F("1.4e-21") > F("1.6e-20")
print("Integrated comparison and 2e-25 price gap verified")

assert F("0.23826376374314652415137625184414661")+U/32 == F("0.23826376374314652415137625809414661")
