"""Independent rational checks for the price estimate and its inherited margins."""

from fractions import Fraction as F
from functools import lru_cache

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
    total = term = x
    for i in range(1, 181):
        term *= -x*x/(2*i)
        total += term/(2*i+1)
    prev = total-term/361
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
mu, cap, eps = F("4e-6"), F("4e-14"), F("2e-9")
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
assert F(".0000137")-F(".000007")-mu > F("1e-8")
assert F(".14")*mu-F("4.9e-7") == F("7e-8")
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
assert D/2 > 29*F(".0002") and F(".0002")*F(".04") > mu
assert F(".0002") > 10*mu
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
assert 2*(F("5e-12")+F("1e-5")) < min(F("1e-4"), 4-F("1e-5"))
assert F("1e-5")/2 > F("1e-6")
print("Curvature in (q,e) verified")

# Set sigma to one for the homogeneous error estimates.
eta, zeta = F("1e-50"), F("1e-43")
assert 10**20*F("1e-18") > 4
assert (dl-3*eta)/(dl+cap) > F(".5")
assert (dl+3*eta)/(dl-cap)+eta < 2
assert 2*(eta/R+2*eta) < zeta
assert 2+4/F(".44") < 13 and 13*zeta+3*eta < 20*zeta
assert 4*20*10**6 < 10**10
assert (1000*zeta)**2 < 10**10*zeta
assert (1+F(13, 1000))/F(".499") < 5
assert 2+3*2+2 < 12 and 12+5*F("1.5") < 30
assert 80**2*10**10*10**27 < 10**44 < 10**70
print("Normalization, rank budgets, Cauchy-Schwarz and final constant verified")
