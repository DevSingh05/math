"""Rational checks for the shifted comparison on both regions."""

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
mu, cap, eps = F(".0016"), F("4e-14"), F("1e-7")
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
assert F(".03133") < D < Dh < F(".03134")
assert F(".00003167") < R < Rh < k/224 and kh < F(".007707")
for x, y, ceiling in [(2*R, "3.84", ".0056"), (F(".001"), "3.1", ".0012"),
                      (F(".02"), "2.06", ".00004"), (F(".06"), "1.555", "5e-6"),
                      (F(".205"), ".825", "4.9e-7")]:
    assert tail(y)[1] < x
    f = tail(F("5.5")-F(y))[1]
    assert 0 < kh*(kh+224*(f-R))/(k+224*(tail("1.5")[0]-Rh)) < F(ceiling)

# Mixed rank lower bounds and the second-stage payment.
diff = 8-2*hh
assert tail("5.2")[1] < eps and tail("7.45")[0] > cap
assert tail(8-2*hl-F("7.45"))[0]-tail(diff-F("5.2"))[1] > F(".40")
tp = F("1e-8")
assert tail("5.62")[1] < tp < eps/3
assert tail("1.29")[1] < F(".1")
assert tail(".71")[1] < F(".24") and tail(".36")[1] < F(".36")
assert tail("1.13")[1] < F(".13")
u = tail(F("1.29")-hl)[0]
u24 = tail(F(".71")-hl)[0]
u36 = tail(F(".36")-hl)[0]
pair = 1-tail(diff-F("1.13"))[1]
extra = 1-tail(diff-F("5.62"))[1]
assert u>F(".13") and pair>F(".999") and extra>F(".978")
assert tail(hh)[0]>F(".42") and u+pair+F(".42") > 2*(1-F(".44")+F(".1"))
loss = (1+1/F(".13"))/2
assert 10*loss<50 and loss*tp < F("1e-6")
assert u+pair+extra > 2+2*F("1e-6")
assert u24+pair+extra > 2*F("1.12")+2*F("1e-6")
assert u36+pair+extra > 2*F("1.20")+2*F("1e-6")
assert 233-lamh-50*mu > 230 and 2*10**6*mu-234 > 230

# Payments for q below .02 and on the remaining sites.
assert F(".354")**2 > F(1, 8) and D/F(".02") > F(3,2)
assert F(".583")**50 * 2**39 > 1 and D/F(".04") > F(39,50)
assert D/F(".003") > 10
temp20 = lambda b: F(".02")*(lg_pair(4/F("3.354"))[0]-b)
temp40 = lambda b: F(".04")*(lg_pair(4/F("3.583"))[0]-b)
temp3 = lambda b: F(".003")*(lg_pair(4/(3+F(1,1024)))[0]-b)
a = F(".20")
for H, W in [(z-4*Rh, ".0056"), (z-F(".002"), ".0012"),
              (temp40(F(".002")), ".0012"), (temp40(F(".04")), ".00004")]:
    assert H > mu+a*kh+(1-a)*F(W)
assert k-F(".00004") > F(".35")*F(".02")
slope = (F("5e-6")-F("4.9e-7"))/F(".29")
steep = (F(".00004")-F(".000005"))/F(".08")
assert 0 < slope < steep < F(".003")-lamh-F(".002")
L = lambda b: max(F("5e-6")+(F(".12")-b)*m for m in [slope,steep]) if b<F(".41") else F("4.9e-7")
yprice = F(".000315")
assert temp20(F(".1")) - L(0) - mu > yprice
assert temp3(F(".24")) - L(0) > yprice
assert temp3(F(".36")) + F(".12")*mu - L(F(".24")) > yprice
assert F(".20")*mu - L(F(".36")) > yprice

# Pointwise gaps on J. When b' < .44, w is at least .001/29.
bad = F("3e-10")
assert z-lamh/2-mu > F(".001")
assert (233-230)*F(".01")-234*cap-mu > F(".001")
assert D*F("1e-8")-234*cap>bad
assert 10**8 < 2**27 and 1/ln2 < 2
assert F(".001")/29 > F(1,2**15)
assert D/17 > mu+F(".0002")
assert F(".001")*D/17 > 234*cap+bad
assert F(".06")**6*2**25 > 1
assert F(".06")*(F(25,6)+1/ln2) < F(".341")
assert F(".06")*D > mu+F(".44")/5000+234*cap+bad
assert ln2_hi*F(".01")/2 < F(".059")**2
assert F(".441")*(1-F("22e-6")) > F(".44")
print("Mixed ranks and payments on all sites verified")

# Estimates normalized by epsilon, except for the support mass.
budget = F(".03134")
U = F("1e-18")
assert budget/yprice < 100 and budget/(a*F(".35")) < 1
assert (budget/a + 100*kh)/224 < F(".005")
assert budget/(lam*R*Q/kh) < F("4e10")
assert 1-(F("4e10")+1)*U/dl > F(".99")
assert budget/lam < F("4e10") and budget/bad < F("1.2e8")
assert 1+2+2*100+F("4e10")+F("1.2e8")+F("4e10") < F("2e11")
assert 2*(F(".99")*R-F("2e11")*U) > F("6e-5")
assert budget/230+5000*budget+F("1.02")*100+1+F(".005")<270

# Use the chord between .02 and the initial target in [.44,.5].
assert tail("2.06")[1] < F(".02")
assert tail(8-hh-F("2.06"))[1] < F("5e-9")
assert tail(8-F("2.06"))[1] < F("2e-9")
# S/K is decreasing in the shift, so its lower bound uses .02 alone.
assert k/(tail("1.5")[1]-R+kh/224) > F(".11")
assert tail(4-hl)[0]-F("5e-9") > F(".00835")*kh
ratio = U/F("6e-5")
assert budget/a*ratio < F("2.7e-15")
b = F(".0088")
assert F(1,224)+1/Q < b
assert (F(1,224)+1/Q-F(".00835")+F(".00125"))/a < b
assert (kh/224-R+F("5e-9"))/yprice < b
assert F(1,230)<b
rank_limit = F(".00028")
assert b*budget+F("5e-9")*270/F(".42") < rank_limit
assert budget/230+100*F("2e-9")<F(".00014")

# Entropy curvature and Taylor upper bound.
c = 8-hh
assert tail(".16")[1] < F(".439") and tail(c-F(".16"))[1] < cap
assert 1/exp_lower(c*c/2-c*F(".16")) < F("2e-13")
assert (8-hl)/(phi0*(1-F(".16")**2/2)) < 21
assert 21*F("2e-13") < F("5e-12")
assert 10**6 < 2**20 and 20**3*F("1e-6") == F(".008")
assert ln2_hi*F(".008") < 1
assert 2*(F("5e-12")+F("2e-6")) < min(F("1e-4"),4/ln2_hi-F("5.6"))
assert 1/(ln2*F(".44")*F(".56"))<6
print("Support mass, joint .00028 rank and curvature budget, and final rate verified")

square = rank_limit*ratio/F("2.8")
assert square < F("1.34e-9")**2
assert F("6e-24")+F("1e-11")*F("1.34e-9")+3*square+F(".00014")*ratio < F("8e-18")
assert (F(".5")-F("1e-12"))*(1-F(102,2**100))>F(".5")-F("1e-10")
assert rank_limit*ratio*10**6<F("2.24e-6")**2
assert F("2.24e-6")+F("1e-10")+F(".06")*F("1.2e8")*ratio<F("3e-6")

def exp_upper(x):
    assert 0<x<140
    t = y = F(1)
    for i in range(1,141):
        t *= x/i
        y += t
    return y+t*x/(141-x)

assert phi0/exp_upper(F(".16")**2/2)>F(1,3)
assert exp_upper(F("1.28"))<4 and exp_upper(F("16.48"))<15000000
assert 96*F("3e-6")+15000000*(270/F(".42")+100)*ratio<F(".001")
assert rank_limit*ratio < F("4.667e-18")
assert F(".23826376374314652415137625184414661")+U/32==F(".23826376374314652418262625184414661")
print("High-rate deficit, exponential moment, selector input and strict decimal verified")
