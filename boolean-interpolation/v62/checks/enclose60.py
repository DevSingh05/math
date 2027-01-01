"""Enclose the zero-cost threshold integral analytically. Run python3 -IB enclose60.py."""
from pathlib import Path
from contextlib import redirect_stdout
from io import StringIO
from fractions import Fraction as F
from math import isqrt
from runpy import run_path
if not __debug__:
    raise RuntimeError('Assertions required.')
with redirect_stdout(StringIO()):
    prior = run_path(str(Path(__file__).with_name('transport59.py')))
B, p, root, decay, tail, density = (prior[n] for n in ('B','p','root','decay','tail','density'))
pi, ln2, P = (prior['env'][n] for n in ('pi','ln2','P'))

def sqrt(a):
    assert a>0
    return B(isqrt(a.a*P),isqrt(a.b*P)+1)

def high_tail(y):
    # Positive series times the Gaussian density.
    assert 8<=y<=12
    term=summed=B(y)
    for i in range(1,401):
        term=term*y*y/(2*i+1)
        summed+=term
    # Every remaining ratio is below 1/2.
    return B('.5')-decay(y*y/2)/root*B(summed.a,(summed+term).b)

def divide(a,b):
    v=[]
    for i in range(len(a)):
        v.append((a[i]-sum(b[j]*v[i-j] for j in range(1,i+1)))/b[0])
    return v

def panel(y):
    r=y+4
    d=[B('.5')-tail(r)]+[v/(i*root) for i,v in
                         enumerate(density(r*r/2,r,F(1,2))[:32],1)]
    a=y+8
    h=[high_tail(a)]+[-v/(i*root) for i,v in
                       enumerate(density(a*a/2,a,F(1,2))[:32],1)]
    t=[sqrt(pi*ln2*h[0])]
    for i in range(1,33):
        t.append((pi*ln2*h[i]-sum(t[j]*t[i-j] for j in range(1,i)))/(2*t[0]))
    u=divide(density(y*y+12*y,2*y+12,1),d)
    v=divide(t,d)
    m=[(8+y)*t[i]+(t[i-1] if i else 0)+v[i]/root for i in range(33)]
    w=[sum(m[j]*u[i-j] for j in range(i+1)) for i in range(33)]
    def integrate(b):
        return sum(2*b[i]/((i+1)*128**(i+1)) for i in range(0,33,2))
    return integrate(u),integrate(w)

# Bounds on the implicit shift.
s=F('4e-8')
assert decay(s*s/2)/root>B('.398')
assert 2*(B('.398')*s)*(B('.398')*s)/ln2>tail(8)/decay(13*s)
assert (1-4*s*s)>(1-F('1e-12'))**2
assert 1/decay((13*s+s*s)/2)<B('1.0000003')
assert 1/root<B('.399') and B('.5')-prior['R']>B('.499')
assert decay(s*s/2)>B('.999999999999')
# Logarithm of the relative factor is between (H-s/2-10^-12)sigma
# and (H+s)sigma, where 8<=H<=13, 0<sigma<=s.
assert (1-(s/2+F('1e-12'))/8)*(1-F('1e-12'))>1-F('1e-8')
assert F('.399')/F('.499')<F('.8')
assert (13+s)*s<F('1e-6')
assert (1+F('.51')*(13+s)*s)*(1+s/8)*(1+F('3e-7'))<1+F('1e-6')
# Taylor disks and the tail after 4.
assert F(97,8)/32/decay(F(12,32)+F(1,2048))<B('.56')
assert 1/decay(F(12,32)+F(1,2048))/B('.44')<4
assert 14*sqrt(pi*ln2*tail(8)*F('1.56'))<1
assert 4*F(1,4)**33/F(3,4)<F('1e-19')
assert 3*decay(63)/19<B('1e-27')
v,w=zip(*(panel(F(2*j+1,128)) for j in range(256)))
a,b=sum(v),sum(w)
e=B('4e-19')
factor=decay(32)/root
low=factor*(a-e+(1-B('1e-8'))*(b-e))
high=factor*(a+e+(1+B('1e-6'))*(b+e)+B('1e-27'))
assert B('8e-16')<low<high<B('9e-16')
print('Zero-cost exponent, lower',low.fmt(48))
print('Zero-cost exponent, upper',high.fmt(48))
# exp(z) bounded by 1+z+z^2/2 and this sum plus z^3 for 0<z<10^-15.
floor=p*(1-(1+high+high*high/2+high*high*high)/32)
ceiling=p*(1-(1+low+low*low/2)/32)-B('5e-30')
print('Best zero-cost expression, lower',floor.fmt(48))
print('Improved expression, upper',ceiling.fmt(48))
print('Strict separation', (floor-ceiling).fmt(48))
assert floor>ceiling

# Theorem 185 uses an explicit smaller shift. Its exponent is
# bounded independently of the budget optimizer.
def old_panel(y):
    r=y+4
    d=[B('.5')-tail(r)]+[v/(i*root) for i,v in
                         enumerate(density(r*r/2,r,F(1,2))[:32],1)]
    u=divide(density(F(257,16)*y+F(5,4)*y*y,F(257,16)+F(5,2)*y,F(5,4)),d)
    w=divide(u,d)
    return B('3.66e-8')*sum(2*((8+y)*u[i]+(u[i-1] if i else 0)+w[i]/root)
                             /((i+1)*128**(i+1)) for i in range(0,33,2))
assert 14*B('3.66e-8')/decay(F(65,16*32)+F(1,4096))<1
extra=sum(old_panel(F(2*j+1,128)) for j in range(256))
prevhigh=factor*(a+e+(1+B('1e-6'))*(extra+e)+B('1e-27'))
assert prevhigh<B('9e-16')
previous=p*(1-(1+prevhigh+prevhigh*prevhigh/2+prevhigh*prevhigh*prevhigh)/32)
print('Theorem 185, lower',previous.fmt(48))
print('Gain over Theorem 185, lower',(previous-ceiling).fmt(48))
assert previous-ceiling>B('8.9e-27')
assert ceiling<B('.238263763743146554415218061101')<floor
assert floor-ceiling>B('3.4e-30')
assert ceiling-B('.23826376374314652447923650184414661')<B('2.993598156e-17')
