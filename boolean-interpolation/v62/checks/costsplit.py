"""Rational checks for the rank comparison, with a common charge for the mass loss."""

from fractions import Fraction as F
from functools import lru_cache

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


# Inputs. The reservations check supplies the last five bounds independently.
U = F("10.725e-18")
wmin = F("6.276e-5")
rms = F("2.79e-9")
shortfall = F("1.37e-6")
moment = F("1.000060")
h0 = F("2.42e-17")
xmax = F("2.17e-17")
C0, C1 = F("2.571967e-15"), F("2.515147e-15")
support = F("247.72")
loss_price = F("1.098e-18")
decimal = F("0.23826376374314652445222000184414661")
mass, corner = F("3.092"), F(".44786")
sensitivity = F(".096")
intercept = F("1.7855e-17")+sensitivity*h0
response, transport = F(".15504"), F("1.00021")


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
hl = hh = F(".165")
dl, dh = tail(4-hl)[0]-Rh, tail(4-hh)[1]-R
lam = lamh = F("1.161425e-12")
mu, cap, eps = F(".00168"), F("4e-14"), F("1e-7")
Q, Qh = k/dh, kh/dl
assert dl > F("1e-5")
assert 243 < support < Q and Qh*(1+lamh*Rh/k) < 248
assert F("1e-4") < D/248 < Dh/243 < F("2e-4")
assert lamh/243 < F("6e-15")
tl, th = tail("3.997")
assert cap < eps < tl and Rh < tl
Jt = Q*(tail(F("3.997")-hl)[0]-th)
assert Jt > max(zh, kh+F("224.92")*(th-R))
assert tail(2)[0] > F(".02") and Q*(F(".02")-tail(2+hl)[1]) > zh
# Off the saddle, pay for the curvature directly.
assert F("1.16033933993625e-12") < lam
assert (lam-F("1.16033933993625e-12"))*Rh/D<loss_price
assert lam/(2*Qh*(1+lamh*Rh/k))-tail("7.835")[1]>F("1e-22")
c=F("7.835")
assert tail(".16")[1]<F(".439") and tail(c-F(".16"))[1]<cap
assert 1/exp_lower(c*c/2-c*F(".16"))<F("2e-13")
assert 2/ln2_hi>F("2.88") and F(".44")*(1-F("22e-6"))>F(".439")
assert 2**20>10**6 and 1/ln2<2
assert F("1e-6")*22**2 < F(".0005")
assert F("1e-4")-F("1e-6")*F(".0005")>F(".00009")
assert F(".00009")/F("3e-13")>200
assert F("3e-13")**2/(4*F(".079"))+F("3e-13")/2**200<F("1e-22")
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
assert 243-lamh-50*mu > 230 and 2*10**6*mu-248 > 230

# Payments for q below .02 and on the remaining sites.
assert F(".354")**2 > F(1, 8) and D/F(".02") > F(3,2)
assert F(".583")**50 * 2**39 > 1 and D/F(".04") > F(39,50)
assert D/F(".003") > 10
temp20 = lambda b: F(".02")*(lg_pair(4/F("3.354"))[0]-b)
temp40 = lambda b: F(".04")*(lg_pair(4/F("3.583"))[0]-b)
temp3 = lambda b: F(".003")*(lg_pair(4/(3+F(1,1024)))[0]-b)
a = F(".17")
for H, W in [(z-4*Rh, ".0056"), (z-F(".002"), ".0012"),
              (temp40(F(".002")), ".0012"), (temp40(F(".04")), ".00004")]:
    assert H > mu+a*kh+(1-a)*F(W)
assert k-F(".00004") > F(".35")*F(".02")
slope = (F("5e-6")-F("4.9e-7"))/F(".29")
steep = (F(".00004")-F(".000005"))/F(".08")
assert 0 < slope < steep < F(".003")-lamh-F(".002")
L = lambda b: max(F("5e-6")+(F(".12")-b)*m for m in [slope,steep]) if b<F(".41") else F("4.9e-7")
yprice = F(".0003347")
assert temp3(F(".41")) > lamh
assert temp20(F(".1")) - L(0) - mu > yprice
assert temp3(F(".24")) - L(0) > yprice
assert temp3(F(".36")) + F(".12")*mu - L(F(".24")) > yprice
assert F(".20")*mu - L(F(".36")) > yprice

# Pointwise gaps on J. When b' < .44, w is at least .001/29.
bad = F("3e-10")
assert z-lamh/2-mu > F(".001")
assert (243-230)*F(".01")-248*cap-mu > F(".001")
assert D*F("1e-8")-248*cap>bad
assert 10**8 < 2**27 and 1/ln2 < 2
assert F(".001")/29 > F(1,2**15)
# First H_2(w) <= 17w, then w >= .001/17 > 2^(-14.5), so H_2(w) <= 16w.
assert (F(".001")/17)**2 > F(1,2**29) and 1/ln2 < F("1.5")
assert D/16 > mu+F(".0002")
assert F(".001")*D/16 > 248*cap+bad
# On exceptional sites Z >= 230m + bad. Reserving lambda (b'-u)_+ leaves 230m.
assert bad > lamh and F(".001")-lamh>F(".44")/5000
assert F(".06")**6*2**25 > 1
assert F(".06")*(F(25,6)+1/ln2) < F(".341")
assert F(".06")*D > mu+F(".44")/5000+248*cap+bad
assert ln2_hi*F(".01")/2 < F(".059")**2
assert F(".441")*(1-F("22e-6")) > F(".44")
print("Mixed ranks and payments on all sites verified")

# Estimates normalized by epsilon, except for the support mass.
budget = F(".03134")
assert budget/yprice < 100 and budget/(a*F(".35")) < 1
assert (budget/a + 100*kh)/224 < F(".005")
assert budget/(lam*R*Q/kh) < F("2.71e10")
assert 1-(F("2.71e10")+1)*U/dl > F(".990")
assert budget/lam < F("2.71e10") and budget/bad < F("1.045e8")
assert 1+2+2*100+F("2.71e10")+F("1.045e8")+F("2.71e10") < F("2e11")
assert budget/230+5000*budget+F("1.02")*100+1+F(".005") < 270

# Projection onto the second forms. The total shortfall and the bound on H
# use only sites with b' < u and hence no part of the reserved positive excess.
assert max(5000,2/yprice)*budget+2*(1+F(".005")) < 202
assert 202 < F(".34")*600
assert tail("1.29")[1] < F(".1")
assert tail(8-hh-F("1.29"))[1] < F("4e-11")
assert 202*F("4e-11")/F(".34") < F("3e-8")
assert F(".005")+2+200 < 203 and 2*203+600 == 1006
assert 2*R-(2*budget/lam+1006)*U > wmin
print("Support mass, shortfall and contraction verified")

# The first upper degree and curvature on active sites.
ratio = U/wmin
level = budget/support+F("3e-8")
assert level*ratio < F("2.8")*rms**2
assert level*ratio < xmax < h0


def exp_upper(x):
    assert 0 < x < 140
    t = y = F(1)
    for i in range(1,141):
        t *= x/i
        y += t
    return y+t*x/(141-x)


assert phi0/exp_upper(F(".16")**2/2)>F(1,3)
assert 1/(ln2*F(".44")*F(".56")) < 6
# On G use qH_2(w/q) <= H_2(w) <= H_2(1e-8) < 29e-8.
assert rms+29*F("1e-8")+F(".06")*F("1.045e8")*ratio < shortfall
assert tail(".151")[1] < F(".44")
assert exp_upper(F("1.208")) < 1+F("39.2")*F(".06") and exp_upper(F("10.32")) < 31000
assert 1+F("39.2")*shortfall+31000*202/F(".34")*ratio < moment
print("High-rate shortfall and normal moment verified")

# At z >= 3.773 the bound on the clipping loss is largest at r=.094.
rmax, zmin = F(".094"), F("3.773")
clip = F("7e-11")
assert F("1.415")**2 > 2 and 0 < 2*rmax**2 < 1
clipping = F(0)
for c, left, right in [("3.091",".001",".0014"),("3",".0014",".002"),
                       ("2.88",".002",".004"),("2.66",".004","1")]:
    c, left, right = map(F,(c,left,right))
    assert tail(c)[1] < left and zmin-c > c*rmax**2
    argument = (zmin-c+c*rmax**2)/(F("1.415")*rmax)
    clipping += right*tail(min(argument,F(8)))[1]
assert clipping < clip
assert (1-rmax**2/2)*F("1.418")**2 > 2 and F("1.418")*phi1 < F(".566")
assert zmin+4>F("7.72") and tail(zmin)[1]<F(".001")
print("Clipping and corner constants through r=.094 verified")

# The line subtracted from the concave error up to tau.
tau = F(".001")
smin, smax = tail("3.835")
f = F(".999754")
assert tail("3.09")[0]>tau and tail("5.03")[1]<(1-f)*tau
assert tail("2.06")[1]<F(".02") and k>F(".0077")
assert 700+budget/a/k<730
coef = F(".008484")
mH = (1-f)*smax/F(".34")
assert 1/F("224.92")+1/Q < coef
assert 1/F("224.92")+1/Q-f*smin/kh < coef*a
assert kh/F("224.92")-R+(1-f)*smax+2*mH < coef*yprice
assert mH*5000 < F(".000235") and mH*F("2.01") < F("1e-7")
assert tau/(tau-smax)*(1-R/smax)<F(".529")
assert 3/F("2.8") < F("1.08")
assert 600*cap+3*F("3e-8")/F("2.8") < F("4e-8")
joint = budget*max(F("1.08")/support,F(".529")*coef,F(1,230)+F(".529")*F(".000235"))
joint += F("4e-8")+F(".529")*F("1e-7")
assert joint < F(".00014075")
assert F(".00014075")*ratio < h0

# Majorant constants. Bound the two density tangents and the hazard.
assert 0 < moment*tail("7.835")[0]-h0
gap = moment*tail("7.835")[1]-h0
for c, bound in [(F("3.90"),C0),(F("3.97"),C1)]:
    assert gap*phi1/exp_lower(8-(4-c)**2/2)/(c*dl) < bound < 4*F("7e-16")
at = F("7.836")
assert phi1/exp_lower(at**2/2) < F("7.96")*tail(at)[0]
at = F("7.79")
haz_lo = phi0/exp_upper(at**2/2)/tail(at)[1]
haz_hi = phi1/exp_lower(at**2/2)/tail(at)[0]
haz_lo, haz_hi = truncate_bounds(haz_lo,haz_hi)
assert 7 < haz_lo < haz_hi < 8
assert moment*tail(at)[1]/exp_lower((8-at)*haz_lo) < F("7e-16")
assert moment*tail(at)[0]*exp_lower(56)/exp_upper((8-at)*haz_hi) > 2
print("Joint chord error, tangent densities and hazard verified")

# Charge alpha to the same three parts of the price, keeping the loss of
# support mass separate. The residual is at least lambda (R sigma - w0/2 - 503 epsilon)_+.
assert max((1+2/F(".34"))/yprice,1/(a*k)) < 21700
assert 5000/F(".34") < 14800 and F("2.01")/F(".34") < 6
pcharge = transport-response
assert 0 < pcharge
# Split off the early part of e at b and retain the curvature residual.
assert F(".24033")+F(".529")*sensitivity < corner
assert pcharge > (F(3)/F("2.8")-1)*sensitivity
j = mass*clip
# The alpha charge has no term in U_2.
assert 1/F("224.92")+1/Q < F(".008483")
assert 1/F("224.92")+1/Q-f*smin/kh < F(".0081")*a
assert kh/F("224.92")-R+(1-f)*smax+2*mH < F(".0081")*yprice
assert corner*F(".0081")+21700*j < corner*F(".008483")
unit = max((pcharge+sensitivity)/support,corner*F(".008483"),
           corner*F(".000235")+14800*j+sensitivity/230)
constant = (pcharge+sensitivity)*F("3e-8")+corner*F("1e-7")+6*j+600*cap*sensitivity
cost = unit*budget+constant
assert unit*lam > 2*intercept
assert cost < F(".000119146")
assert F(".00011917") < intercept*(2*R-1006*U)/U
assert cost*U < intercept*(2*R-1006*U)
assert F(".23826376374314652415137625184414661")+(U-loss_price)/32 == decimal
print("Separated charges, mass correction and strict lower decimal verified")
