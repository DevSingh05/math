"""Interval check for the affine flat bound. Run with python3 -IB flats58.py."""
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
    # exp(-v), 0 <= v <= 48. Taylor bound for the divided argument.
    assert 0 <= v <= 48
    t = B(v)/64
    a = b = B(1)
    for i in range(1,61):
        a = -a*t/i
        b = b+a
    h = B((b-a).a,b.b)
    for _ in range(6):
        h *= h
    return h

def density(c,b,d):
    # exp(-c-bx-dx^2).
    a = [decay(c),-b*decay(c)]
    for i in range(2,33):
        a.append((-b*a[-1]-2*d*a[-2])/i)
    return a

def panel(y):
    q = [1-tail(y)] + [a/(i*root) for i,a in
                         enumerate(density(y*y/2,y,F(1,2))[:32],1)]
    u = density(y*y+8*y,2*y+8,1)
    for denominator in (q[0],q[0]-R):
        # Divide by Phi(y+x), then Phi(y+x)-R through degree 32.
        for i in range(33):
            u[i] = (u[i]-sum(q[j]*u[i-j] for j in range(1,i+1)))/denominator
    return sum(2*u[i]/((i+1)*32**(i+1)) for i in range(0,33,2))

assert 15*F(1,4)**33/F(3,4) < F('3e-19')
integral = sum(panel(F(2*i+1,32)) for i in range(64))
error = B('12e-19')
scale = R*decay(24)/root
low, high = scale*(integral-error), scale*(integral+error)
print('Exponent, lower',low.fmt(40))
print('Exponent, upper',high.fmt(40))
eta = low-low*low/2
print('Opposite layer, lower',eta.fmt(40))
old = p-p/(32*(1-B('6.21270438952e-17')))
now = p-p/(32*(1-eta))
print('Upper comparison',now.fmt(48))
print('Improvement', (old-now).fmt(48))
print('Gap above the printed lower bound',
      (now-B('.23826376374314652447903250184414661')).fmt(48))

assert R < B('.000032')
assert low > B('1.97215503190602619e-16')
assert high < B('1.97215503190602621e-16')
assert eta > B('1.972155031906026e-16')
assert now < B('.238263763743146559285254191')
assert old-now > B('1.03828e-18')
assert now-B('.23826376374314652447903250184414661') < B('3.480623e-17')
