"""Rational checks for the rank comparison, with a common charge for the mass loss."""

from fractions import Fraction as F
from functools import lru_cache

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


# The allocation check supplies the mass, corner, intercept, response and transport.
U = F("12.923e-18")
wmin = F("6.263e-5")
rms = F("3.04e-9")
shortfall = F("1.61e-6")
moment = F("1.000074")
h0 = F("5e-17")
xmax = F("2.57e-17")
support = F("255.21314")
loss_price = F("2.431472e-18")
decimal = F("0.23826376374314652447923650184414661")
mass, corner = F("3.429"), F(".453162")
sensitivity = F(".1110982")
intercept = F("1.7721944e-17")+sensitivity*h0
response, transport = F(".1818586"), F("1.000001")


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
p0, p1 = F(".24594969160582"), F(".24594969160583")
D, Dh = lg_pair((1-p1)/(3*p1))[0], lg_pair((1-p0)/(3*p0))[1]
z, zh = lg_pair(4*(1-p1)/3)[0], lg_pair(4*(1-p0)/3)[1]
assert lg_pair(4*(1-p0)/3)[0] - 2*Rh > p0*Dh
assert lg_pair(4*(1-p1)/3)[1] - 2*R < p1*D
k, kh = z-2*Rh, zh-2*R
assert F("1e-5") < R < Rh < F("1e-4")
assert F(".03") < D < Dh < 1 and F(".0011") < z < 1
assert 0 < k < kh < 1
hl = hh = F(".1614")
dl, dh = tail(4-hl)[0]-Rh, tail(4-hh)[1]-R
lam = lamh = F("1.162745e-12")
mu, cap, eps = F(".00168"), F("4e-14"), F("1e-7")
Q, Qh = k/dh, kh/dl
assert dl > F("1e-5")
assert 243 < support < Q and Qh*(1+lamh*Rh/k) < 256
assert F("1e-4") < D/256 < Dh/243 < F("2e-4")
assert lamh/243 < F("6e-15")
tl, th = tail("3.997")
assert cap < eps < tl and Rh < tl
Jt = Q*(tail(F("3.997")-hl)[0]-th)
assert Jt > max(zh, kh+F("224.92")*(th-R))
assert tail(2)[0] > F(".02") and Q*(F(".02")-tail(2+hl)[1]) > zh
# Off the saddle, pay for the curvature directly.
assert F("1.16033933993625e-12") < lam
assert (lam-F("1.16033933993625e-12"))*Rh/D<loss_price
assert lam/(2*Qh*(1+lamh*Rh/k))-tail("7.8386")[1]>F("1e-22")
c=F("7.8386")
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
assert F(".03133") < D < Dh < F(".03133504")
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
assert tail("1.282")[1]<F(".1")
assert tail(".71")[1] < F(".24") and tail(".36")[1] < F(".36")
assert tail("1.13")[1] < F(".13")
u = tail(F("1.282")-hl)[0]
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
assert 243-lamh-50*mu > 230 and 2*10**6*mu-256 > 230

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
assert (243-230)*F(".01")-256*cap-mu > F(".001")
assert D*F("1e-8")-256*cap>bad
assert 10**8 < 2**27 and 1/ln2 < 2
assert F(".001")/29 > F(1,2**15)
# First H_2(w) <= 17w, then w >= .001/17 > 2^(-14.5), so H_2(w) <= 16w.
assert (F(".001")/17)**2 > F(1,2**29) and 1/ln2 < F("1.5")
assert D/16 > mu+F(".0002")
assert F(".001")*D/16 > 256*cap+bad
# On exceptional sites Z >= 230m + bad. Reserving lambda (b'-u)_+ leaves 230m.
assert bad > lamh and F(".001")-lamh>F(".44")/5000
assert F(".06")**6*2**25 > 1
assert F(".06")*(F(25,6)+1/ln2) < F(".341")
assert F(".06")*D > mu+F(".44")/5000+256*cap+bad
assert ln2_hi*F(".01")/2 < F(".059")**2
assert F(".441")*(1-F("22e-6")) > F(".44")
print("Mixed ranks and payments on all sites verified")

# Estimates normalized by epsilon, except for the support mass.
budget = F(".03133504")
assert budget/yprice < 100 and budget/(a*F(".35")) < 1
assert (budget/a + 100*kh)/224 < F(".005")
assert budget/(lam*R*Q/kh) < F("2.71e10")
assert 1-(F("2.71e10")+1)*U/dl > F(".988")
assert budget/lam < F("2.71e10") and budget/bad < F("1.045e8")
assert 1+2+2*100+F("2.71e10")+F("1.045e8")+F("2.71e10") < F("2e11")
assert budget/230+5000*budget+F("1.02")*100+1+F(".005") < 270

# Projection onto the second forms. The total shortfall and the bound on H
# use only sites with b' < u and hence no part of the reserved positive excess.
assert max(5000,2/yprice)*budget+2*(1+F(".005")) < 202
assert 202 < F(".34")*600
assert tail("1.29")[1]<F(".1")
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

# The score tail argument also holds with the enlarged moment.
a_score, u_score = F("15.48"), F("1.29")
assert 1 + (moment-1)*(exp_upper(a_score*u_score)-1)/(exp_lower(8*u_score)-1) < F("2.7")
D_score, h_score = F("8.9"), F(".12")
zmin = F("3.775")
assert (a_score-zmin-4)**2 < 3*D_score**2/4 < (zmin+4)**2
assert a_score-u_score > 14 and F(".10")**2 < h_score**2*3/4
exponent = (a_score**2-D_score**2)/2-F("4.2")*D_score
assert h_score/(D_score-h_score)*F(".4")*F("2.7")/14/exp_lower(exponent) < F("4e-22")

# For strengths up to two, use a symmetric interval for the hazard.
d = F("3.8386")
T = F(".05")
assert d+4-3*T > F("7.68")
assert d+4+1/F("7.68") < F("7.97")
assert d-T+F("2.71") > F("6.49")
assert F("7.97")-F("6.49")==F("1.48")
assert F("1.48")*exp_upper(F(".148")) < F("1.75")
assert F(".12")*F(".4")*exp_upper(F("1.2"))/100/exp_lower(50)<F("5e-25")

# The event w' > .05 forces the independent normal below -8.
rmax = F(".122")
clip = F("7e-16")
assert F("1.415")**2 > 2 and 0 < 2*rmax**2 < 1
assert tail("1.65")[1] < F(".05")
assert zmin-F("1.65") > 8*F("1.415")*rmax
assert tail(8)[1] < clip
assert F("7.97")-F("7.73")==F(".24")
assert zmin+4>F("7.73") and tail(zmin)[1]<F(".05")
print("Score tail and clipping through r=.122 verified")

# The line subtracted from the concave error up to tau.
tau = F(".05")
smin, smax = tail("3.8386")
f = F(".9965")
assert tail("1.64")[0]>tau and tail("3.58")[1]<(1-f)*tau
assert tail("2.06")[1]<F(".02") and k>F(".0077")
assert 700+budget/a/k<730
coef = F(".013")
mH = (1-f)*smax/F(".34")
assert 1/F("224.92")+1/Q < coef
assert 1/F("224.92")+1/Q-f*smin/kh < coef*a
assert kh/F("224.92")-R+(1-f)*smax+2*mH < coef*yprice
assert mH*5000 < F(".0033") and mH*F("2.01") < F("1.3e-6")
assert tau/(tau-smax)*(1-R/smax)<F(".49")
assert 3/F("2.8") < F("1.08")
assert 600*cap+3*F("3e-8")/F("2.8") < F("4e-8")
joint = budget*max(F("1.08")/support,F(".49")*coef,F(1,230)+F(".49")*F(".0033"))
joint += F("4e-8")+F(".49")*F("1.3e-6")
assert joint < F(".000201")
assert F(".000201")*ratio < h0

# The gain check also verifies all tangent coefficients.
assert 0 < moment*tail("7.8386")[0]-h0
for i in range(6):
    c=F("3.8386")+(i+F(1,2))*F(".0269")
    assert 0<c<4
    assert moment*tail("7.8386")[1]*phi1/exp_lower(8-(4-c)**2/2)/(c*dl)<4*F("7e-16")
at=F("7.839")
assert phi1/exp_lower(at**2/2)<F("7.97")*tail(at)[0]
for i in range(4):
    at=F("7.8186")-i*F(".04")
    haz_lo = phi0/exp_upper(at**2/2)/tail(at)[1]
    haz_hi = phi1/exp_lower(at**2/2)/tail(at)[0]
    haz_lo, haz_hi = truncate_bounds(haz_lo,haz_hi)
    assert 7 < haz_lo < haz_hi < 8
    assert moment*tail(at)[1]/exp_lower((8-at)*haz_lo) < F("7e-16")
    assert moment*tail(at)[0]*exp_lower(56)/exp_upper((8-at)*haz_hi) > 2
print("Joint chord error, density and tail tangents verified")

# The contraction shortfall C bounds .34 |H| and the total shift error.
# Each triple is ordered U_2, T', N. First use E_D <= K_D/.35 and
# 224.92 E_r <= U_2 + K_D + k y.
r0=1/F("224.92")
C=(F(".009"),6000,5000)
alpha=(F(".027"),21700,14800)
assert 2*r0 < C[0]
assert 2*(1/F(".35")+r0)<C[1]*a
assert 2*(1+r0*kh)<C[1]*yprice and 1<230*C[2]
assert C[0]/F(".34")<alpha[0]
assert max(1/yprice,1/(a*k))+C[1]/F(".34")<alpha[1]
assert C[2]/F(".34")<alpha[2]
# The coarse estimates above continue to apply.
assert max(C)*budget < 202
# Split the original bound on e(b). Keep the full coefficient on U_2.
old=r0+1/Q
assert old-f*smin/kh+mH*C[1]*a < F(".013")*a
assert kh*r0-R+(1-f)*smax+mH*C[1]*yprice < F(".013")*yprice
assert mH*C[2]<F(".0033")
# New bound from nested kernels, using k = Q (b-R) with unrounded Q.
line=(1-f)*smax/f
assert line*alpha[1]<F(".0048") and line*alpha[2]<F(".0033")
mix=F(".980")
adjusted=(1-mix)*(old+mH*C[0])+mix*(smax/k+line*alpha[0])
assert adjusted<F(".00803453")
# For reciprocal corner location in [1/b,1/R] the joint charge is convex.
# Check the endpoints b and R separately.
assert 0<1-Rh/smin<1-R/smax<1
assert F("3.8386")-F(".05")>zmin
gamma=tau/(tau-smax)
assert F(".23977")+sensitivity*(1-R/smax)*gamma<corner
assert F(".00787")+mix*corner*gamma<corner
assert (1-mix)*F(".013")+mix*F(".0048")<F(".005")
print("Contraction, mixed rank estimate and chord charge verified")

pcharge=transport-response
assert pcharge>(3/F("2.8")-1)*sensitivity
j=mass*clip
v=((pcharge+sensitivity)*F("4e-11")+sensitivity*cap)/F(".34")
e=(F(".00803453"),F(".005"),F(".0033"))
payment=[corner*e[i]+j*alpha[i]+v*C[i] for i in range(3)]
payment[2]+=sensitivity/230
unit=(pcharge+sensitivity)/support
print("Unit and payments",float(unit),list(map(float,payment)))
assert max(payment)<unit
assert unit*lam>2*intercept

print("Bounds",float(unit*budget),float(intercept*(2*R-1006*U)/U))
assert unit*budget<F(".0001140921")<F(".0001140922")<intercept*(2*R-1006*U)/U
assert U-loss_price==F("10.491528e-18")
assert F(".23826376374314652415137625184414661")+(U-loss_price)/32==decimal
assert (U-loss_price-F("10.485e-18"))/32==F("2.04e-22")
print("Four payments, mass correction and strict lower decimal verified")
