"""Interval check for the shifted affine bound. Run with python3 -IB transport59.py."""
from pathlib import Path
from contextlib import redirect_stdout
from io import StringIO
from runpy import run_path
from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("Use assertions for verification.")
with redirect_stdout(StringIO()):
    env = run_path(str(Path(__file__).with_name('prices.py')))
B, tail, root, p, R = (env[k] for k in ('Box','tail','root','p','R'))

def decay(v):
    # exp(-v), 0 <= v <= 90. Taylor bound for the divided argument.
    assert 0 <= v <= 90
    t = B(v)/128
    a = b = B(1)
    for i in range(1,61):
        a = -a*t/i
        b = b+a
    h = B((b-a).a,b.b)
    for _ in range(7):
        h *= h
    return h

def density(c,b,d):
    # exp(-c-bx-dx^2).
    a = [decay(c),-b*decay(c)]
    for i in range(2,33):
        a.append((-b*a[-1]-2*d*a[-2])/i)
    return a

def panel(y):
    # Divide a Gaussian plus a linear times a Gaussian by 1/2-Phi(-4-y).
    a = y+4
    q = [B('.5')-tail(a)] + [v/(i*root) for i,v in
                             enumerate(density(a*a/2,a,F(1,2))[:32],1)]
    u = density(y*y+12*y,2*y+12,1)
    v = density((5*y*y/4)+F(257,16)*y,F(5,2)*y+F(257,16),F(5,4))
    for i in range(33):
        u[i] += B('3.66e-8')*((B('8.7978')+y)*v[i]+(v[i-1] if i else 0))
        u[i] = (u[i]-sum(q[j]*u[i-j] for j in range(1,i+1)))/q[0]
    return sum(2*u[i]/((i+1)*32**(i+1)) for i in range(0,33,2))

assert 15*F(1,4)**33/F(3,4)<F('3e-19')
assert R<B('.000032') and tail(8)>B('6.20e-16')
assert B('2.89')*(B('.4')*B('3.66e-8'))*(B('.4')*B('3.66e-8'))<B('6.20e-16')
assert 1/(2*env['ln2']*(B('.5')-B('2e-8'))*B('.5')) < B('2.89')
assert B('.39894')<decay(F('1e-14'))/root<1/root+B('1e-13')<B('.399')
assert R/B('.4999')<B('.000064')
integral=sum(panel(F(2*i+1,32)) for i in range(64))
error=B('12e-19')
scale=decay(32)/root
low,high=scale*(integral-error),scale*(integral+error)
print('Integral minorant, lower',low.fmt(44))
print('Integral minorant, upper',high.fmt(44))
old=B('1.97215503190602621e-16')
old_lower=p*(1-1/(32*(1-old)))
new_upper=p*(1-(1+low+low*low/2)/32)
print('Upper expression, upper',new_upper.fmt(48))
print('Improvement, lower', (old_lower-new_upper).fmt(48))
print('Gap above printed lower, upper',
      (new_upper-B('.23826376374314652447923650184414661')).fmt(48))


assert low>B('8.3084571773778927e-16')
assert new_upper<B('.238263763743146554415218071')
assert old_lower-new_upper>B('4.87003612e-18')
assert new_upper-B('.23826376374314652447923650184414661')<B('2.993599e-17')
