"""Independent exact comparisons for the mixed rank and deficit bounds.

Only the Python standard library is needed. All comparisons use rational
numbers. The printed interval endpoints are rounded outwards.
"""
from fractions import Fraction as F
from math import isqrt


def require(ok, label):
    if not ok:
        raise ArithmeticError(label)


def lower(x, places=56):
    unit = 10**places
    return F((x*unit)//1, unit)


def upper(x, places=56):
    return -lower(-x, places)


def show(label, left, right, places=22):
    def exact_decimal(x):
        unit = 10**places
        whole, fraction = divmod(int(x*unit), unit)
        return f'{whole}.{fraction:0{places}d}'
    require(0 <= left <= right, label)
    print(label, '[', exact_decimal(lower(left, places)), ',',
          exact_decimal(upper(right, places)), ']')


# Machin's identity and alternating bounds. Each upper partial sum adds
# the first omitted term of the lower sum.
def atan_reciprocal(n):
    x = F(1, n)
    v = sum((-1)**j * x**(2*j+1)/(2*j+1) for j in range(60))
    return v, v + x**121/121


a, b = atan_reciprocal(5)
c, d = atan_reciprocal(239)
pi_lo, pi_hi = 16*a-4*d, 16*b-4*c
root_lo = F(isqrt((2*pi_lo * 10**120)//1), 10**60)
root_hi = root_lo + F(1, 10**60)
require(root_lo**2 < 2*pi_lo < 2*pi_hi < root_hi**2, 'square root')


def tail(x):
    # Integrate the degree 179 and 180 Taylor polynomials of exp(-t)
    # at t=y^2/2. The remainder has the sign of the next derivative.
    x = F(x)
    require(0 <= x <= 6, 'tail input')
    term = x
    integral_lo = x
    for j in range(1, 180):
        term *= -x*x/(2*j)
        integral_lo += term/(2*j+1)
    integral_hi = integral_lo - term*x*x/(360*361)
    require(0 <= integral_lo <= integral_hi, 'normal integral')
    return (lower(F(1, 2) - integral_hi/root_lo),
            upper(F(1, 2) - integral_lo/root_hi))


def ln1p(x):
    x = F(x)
    require(0 <= x <= F(1, 2), 'logarithm input')
    n = 44 if x < F(1, 32) else 220
    term = F(-1)
    acc = F(0)
    for j in range(1, n+1):
        term *= -x
        acc += term/j
    return lower(acc), upper(acc - term*x/(n+1))


# ln(2) = ln(3/2) + ln(4/3).
ln_2 = tuple(x+y for x, y in zip(ln1p(F(1, 2)), ln1p(F(1, 3))))


def bits(x):
    lo, hi = ln1p(x-1)
    return lower(lo/ln_2[1]), upper(hi/ln_2[0])


def parameters(x):
    return bits(4*(1-x)/3), bits((1-x)/(3*x))


R, Rh = tail(4)
p = F('.245949691605828707923652461035')
ph = p + F(1, 10**30)
require(0 < p < ph < F(1, 4), 'root inside increasing entropy branch')
z_at_p, D_at_p = parameters(p)
z_at_ph, D_at_ph = parameters(ph)
# The derivative of z(x)-x D(x)-2R is -D(x).
require(z_at_p[0] > p*D_at_p[1]+2*Rh, 'lower entropy root')
require(z_at_ph[1] < ph*D_at_ph[0]+2*R, 'upper entropy root')
D, Dh = D_at_ph[0], D_at_p[1]
z, zh = z_at_ph[0], z_at_p[1]
s, sh = z-Rh, zh-R
k, kh = p*D, ph*Dh
tau, tauh = tail('3.997')
u, uh = tail('1.092')
slope = F('157.63')
charge = F('.000003621')
floor = F('.0000015')
cut = F('.41433')
mid, last = F('.02'), F('.0024')
require(0 < R <= Rh < tau <= tauh < s <= sh < u <= uh < 1, 'rates')
require(0 < k <= kh and 0 < charge < last < mid < 1, 'parameters')
require(2*Rh < F('.005') < F('.1') < cut < F('.98'), 'intervals')
require(tauh < F('.98') and 0 < floor < floor + 2*charge*Rh < z,
        'endpoint ordering and adjusted constant')
for name, l, h in [('R', R, Rh), ('p', p, ph), ('s', s, sh), ('k', k, kh),
                   ('D', D, Dh), ('z', z, zh), ('tau', tau, tauh), ('u', u, uh)]:
    show(name, l, h)


def qtail_bracket(lo, hi, value_lo, value_hi):
    # Q(x)=Phi(-x) decreases. Enclose Q^(-1) on the given interval.
    lo, hi = F(lo), F(hi)
    require(tail(lo)[0] > value_hi >= value_lo > tail(hi)[1], 'normal inverse')
    return lo, hi


v, vh = qtail_bracket('2.42101999651', '2.42101999652', s, sh)
shift, shift_h = 4-vh, 4-v
require(shift > F('1.578979'), 'shift bound in the revised check')
J_left = tail(F('3.997')-shift)[0]-tauh
J_hi = tail(F('3.997')-shift_h)[1]-tau
require(J_left > max(zh, kh+slope*(tauh-R)), 'low rank chord')
require(tail(F('3.997')-F('1.578979'))[0]-tauh >
        max(zh, kh+slope*(tauh-R)), 'rounded shift still suffices')
require(tail('2.05')[0] > F('.02'), 'quantile near .98')
require(F('.02') - tail(F('2.05')+F('1.578979'))[1] > zh, 'right chord')
show('J(tau) minus target', J_left-kh-slope*(tauh-R), J_hi-k-slope*(tau-Rh))

beta = k/(slope*(uh-R)+k)
betah = kh/(slope*(u-Rh)+kh)
require(0 < beta <= betah < 1 and k-slope*Rh > 0, 'mixture')


def W(b, lo, hi, rough, claim):
    b, rough, claim = F(b), F(rough), F(claim)
    x, xh = qtail_bracket(lo, hi, b/2, b/2)
    f_lo = tail(F('5.092')-x)[0]
    f_hi = tail(F('5.092')-xh)[1]
    w_lo, w_hi = beta*(k+slope*(f_lo-Rh)), betah*(kh+slope*(f_hi-R))
    require(xh < rough, 'rounded inverse')
    coarse = betah*(kh+slope*(tail(F('5.092')-rough)[1]-R))
    require(0 < w_lo <= w_hi <= coarse < claim, 'W comparison')
    show(f'W({b})', w_lo, w_hi)


W('.005', '2.80703376834', '2.80703376835', '2.80704', '.001')
W('.1', '1.64485362695', '1.64485362696', '1.64486', '.000017')
W(cut, '.81629750682', '.81629750683', '.816299', floor)
require(z-F('.005') > F('.001'), 'first line')
require(D > 13*last and D > mid*F(3, 2), 'lower bounds on tilt')
require(F('.354')**2 > F(1, 8), '2^(-3/2)')
require(mid*(bits(4/(3+F('.354')))[0]-F('.1')) > F('.003'), 'second line')
intercept = bits(4/(3+F(1, 8192)))[0]
require(last*(intercept-F('.1')) > F('.000017'), 'third line on left')
require(last*(intercept-cut) > floor, 'third line at cut')
require(charge*(cut-2*Rh) > floor, 'adjusted constant at cut')
require(bits(F(4, 3))[1] < F('.98'), 'nonpositive lines at the right')
show('charge at cut', charge*(cut-2*Rh), charge*(cut-2*R))

absolute, absolute_h = charge*R, charge*Rh
loss, loss_h = absolute/(32*Dh), absolute_h/(32*D)
guarantee, guarantee_h = 31*p/32-loss_h, 31*ph/32-loss
require(absolute_h < F('1.14682e-10'), 'absolute loss')
require(loss_h < F('1.14371e-10'), 'width loss')
require(guarantee > F('.23826376362877620224543') >
        F('.238263763628767') > F('.23826376362876'), 'fixed widths')
require(31*ph/32 < F('.238263763744'), 'prior upper cap')
show('width loss', loss, loss_h, 26)
show('lower bound expression', guarantee, guarantee_h, 26)
show('31p/32', 31*p/32, 31*ph/32, 26)
require(100*(F('.238263763744')-F('.23826376362876')) < F('1.16e-8'), 'printed gap')
require(guarantee-F('.23822892014480')>F('.00003484348'), 'earlier expression')
print('Printed gap below 1.16e-8 percentage points. All rational checks passed.')
