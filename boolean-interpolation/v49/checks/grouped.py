"""Rational certificates for two successive projections using the intervals of Section 37."""
from fractions import Fraction as F
from functools import lru_cache
from math import factorial, isqrt


def require(condition, label):
    if not condition:
        raise ArithmeticError(label)


def down(x, places=60):
    return F(x * 10**places // 1, 10**places)


def up(x, places=60):
    return -down(-x, places)


def show(label, lo, hi, places=30):
    def decimal(x):
        whole, fract = divmod(int(x * 10**places), 10**places)
        return f'{whole}.{fract:0{places}}'
    require(0 <= lo <= hi, label)
    print(label, '[', decimal(down(lo, places)), ',', decimal(up(hi, places)), ']')


# π = 6 arcsin(1/2). The ratio of consecutive terms stays below 1/4.
term = F(3)
pi = F(0)
for n in range(120):
    pi += term
    term *= F((2*n+1)**2, 8*(n+1)*(2*n+3))
pi_hi = pi + 4*term/3
root = F(isqrt((2*pi*10**130)//1), 10**65)
root_hi = root + F(1,10**65)
require(root**2 < 2*pi < 2*pi_hi < root_hi**2, 'normalizing constant')


@lru_cache(None)
def tail(x):
    # Φ(x) - 1/2 = [x + x^3/3 + x^5/(3*5) + ...]/[sqrt(2π) exp(x²/2)].
    # Both series have nonnegative terms. Beyond term 190, both ratios
    # are below 1/10 on the full input interval.
    x = F(x)
    require(0 <= x <= 6, 'tail input')
    t = x
    a = c = F(0)
    r = F(1)
    for j in range(190):
        a += t
        c += r
        t *= x*x/(2*j+3)
        r *= x*x/(2*j+2)
    lo = F(1, 2) - (a+10*t/9)/(root*c)
    hi = F(1, 2) - a/(root_hi*(c+10*r/9))
    return down(lo), up(hi)


def ln(x):
    y = (x-1)/(x+1)
    require(0 <= y <= F(1, 3), 'logarithm input')
    steps = 80 if y > F(1, 8) else 40
    acc = sum(2*y**(2*i+1)/(2*i+1) for i in range(steps))
    return down(acc), up(acc+2*y**(2*steps+1)/((2*steps+1)*(1-y*y)))


ln2, ln2h = ln(F(2))


def bits(x):
    a, b = ln(x)
    return down(a/ln2h), up(b/ln2)


R, Rh = tail(4)
p = F('.245949691605828707923652461035')
ph = p + F('1e-30')
# z(x) - x D(x) - 2R decreases strictly on this part of the entropy curve.
z, za = bits(4*(1-ph)/3)
zb, zh = bits(4*(1-p)/3)
D, Da = bits((1-ph)/(3*ph))
Db, Dh = bits((1-p)/(3*p))
require(0 < p < ph < F(1, 4) and za < ph*D+2*R and zb > p*Dh+2*Rh,
        'entropy root')
k, kh = p*D, ph*Dh
require(0 < R < Rh and 0 < k < kh and 0 < D < Dh, 'constants')
mid = F('.02')
require(D > 3*mid/2 and F('.354')**2 > F(1,8), 'middle temperature')
require(mid*(bits(4/(3+F('.354')))[0]-F('.1')) > F('.003'), 'middle line')
require(Dh < 2*mid and mid*bits(F(16,13))[1] < F('.006'), 'middle upper bound')
require(bits(F(4,3))[1] < F('.98'), 'right interval')
require(tail(2)[0] > F('.02') > tail(F('2.1'))[1], 'quantile at .98')


step, tau_arg, A, v, lam, mu, cut, temp=map(F,(
    "1e-12","3.99897902398","230.317401765","1.01415","3.0936893e-7",
    "6.159e-7",".4150374992788",".0005"))
floor, floorh = lam*(cut-2*Rh), lam*(cut-2*R)
retain_delta=True
s, sh = tail(4-step)
tau, tauh = tail(tau_arg)
u, uh = tail(v)
require(Rh < s < sh < tau < tauh < u < uh < 1, 'distinct rates')
k0, k0h = s-Rh, sh-R
require(0 < k0 < k0h < k, 'thinner band')
q, qh = k/k0h, kh/k0
require(1 < q < qh and 0 < lam < temp < mid < 1, 'scale and temperatures')
j = q*(tail(tau_arg-step)[0] - tauh)
jh = qh*(tail(tau_arg-step)[1] - tau)
require(j > kh+A*(tauh-R), 'small rank chord')
# For the refined choices J need only dominate z-b, .006 and the floor.
require(j > max(zh-tau, F('.006'), floorh+2*lam*Rh), 'left X endpoint')
require(q*(tail(F('2.1'))[0] - tail(F('2.1')+step)[1]) > zh,
        'right X endpoint')
show('q', q, qh, 12)
show('J(tau) - k - A(tau-R)', j-kh-A*(tauh-R), jh-k-A*(tau-Rh))
show('J(tau) - z + tau', j-zh+tau, jh-z+tauh)

L, Lh = k/(uh-R), kh/(u-Rh)
correction = lam*(1+A*R/kh) if retain_delta else 0
correction_h = lam*(1+A*Rh/k) if retain_delta else 0
beta = (L-correction_h)/(Lh+A)
betah = (Lh-correction)/(L+A)
require(0 < beta < betah < 1, 'mixture')

def W(b, arg, target):
    xh = F(arg)
    x = xh - F('1e-13')
    require(tail(x)[0] > b/2 > tail(xh)[1], 'inverse bracket')
    f, fh = tail(4+v-x)[0], tail(4+v-xh)[1]
    require(0 < f < fh < u, 'sign in W')
    lo = k-(1-beta)*Lh*(uh-f)
    hi = kh-(1-betah)*L*(u-fh)
    require(0 < lo < hi < target, 'upper bound on W')
    show(f'W({b})', lo, hi, 24)
    return lo,hi

a, nu, delta = map(F,('.20674','6.747e-8','1e-10'))
require(2*Rh < F('.005') < F('.1') < 2*a < cut < F('.98'), 'intervals')
require(a > F('.2') and tail('1.3')[1] < F('.1'), 'two rank thresholds')
# Upper Mills bound at 6.7 by exp(-6.7^2/2)/(6.7 sqrt(2pi)).
x=F('6.7')
exp_lower=sum((x*x/2)**i / factorial(i) for i in range(60))
require(x*root*exp_lower*delta>1,'opposite rank error')
require(z-F('.005')>F('.001'), 'first line')
require(D>62*temp, 'last temperature')
intercept=bits(4/(3+F(1,2**62)))[0]
require(intercept>cut, 'positive temperature line')
require(temp*(intercept-F('.1'))>F('.000020'), 'last line on left')
W(F('.005'), '2.8070337683439', F('.001'))
W(F('.1'), '1.6448536269515', F('.000020'))
require(0<mu*5+nu<temp-lam, 'slope for the first group')
require(4+v>5 and root>F('2.5'), 'strict convexity comparison')
for r, arg in [(a,'.8177849380703'),(cut,'.2146053806095')]:
    xh=F(arg)
    x=xh-F('1e-13')
    lo,hi=W(2*r,arg,F('.000001'))
    if r==a:
        require(temp*(intercept-2*a)>hi,'left temperature at group cut')
    clo=(1-tail(4-xh)[1])/r
    chi=(1-tail(4-x)[0])/r
    lower=floor+mu*(cut*clo-1)+nu*(cut-r-delta)-hi
    upper=floorh+mu*(cut*chi-1)+nu*(cut-r-delta)-lo
    show(f'c({r})',clo,chi,24)
    show(f'positive chord margin at {r}',lower,upper,28)
    require(lower>0, 'projected rank margin')
w1=kh-(1-betah)*L*u
w0=k-(1-beta)*Lh*uh
lower=floor+mu*(cut*clo-1)+nu*(cut-1-delta)-w1
upper=floorh+mu*(cut*chi-1)+nu*(cut-1-delta)-w0
show('positive chord margin at 1',lower,upper,28)
require(lower>0,'final endpoint')
loss,lossh=lam*R/(32*Dh),lam*Rh/(32*D)
guarantee,guaranteeh=31*p/32-lossh,31*ph/32-loss
show('density loss',loss,lossh,32)
show('lower expression',guarantee,guaranteeh,36)
require(guarantee>F('.23826376373337505'),'claimed lower bound')
previous=F('8.83930052e-7')
oldlo,oldhi=31*p/32-previous*Rh/(32*D),31*ph/32-previous*R/(32*Dh)
require(guarantee-oldhi>F('1.8147e-11'),'strict improvement')
require(31*ph/32-guarantee<F('9.772e-12'),'gap')
require(lower>F('4e-15'),'last margin')
show('previous expression',oldlo,oldhi,36)
show('gain',guarantee-oldhi,guaranteeh-oldlo,36)
print('All rational checks passed.')
