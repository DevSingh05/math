"""Rational inequalities for the disjoint tree construction. Python 3.11 or later."""
from fractions import Fraction as F
from math import comb, factorial
from pathlib import Path
from contextlib import redirect_stdout
from io import StringIO
from runpy import run_path

if not __debug__:
    raise RuntimeError("Please enable assertions.")

m, a = F(1,20000), F(52,1000)
b = 4+a
# Bound integral from -a to 4 of exp(t^2/2).
def integral(z):
    terms = [z*(z*z/2)**k/((2*k+1)*factorial(k)) for k in range(26)]
    return sum(terms[:-1])+terms[-1]/(1-z*z/52)

J = integral(F(4))+integral(a)
assert J < 807
c = 4*m*807
assert c == F('0.1614')

def lower_exp(x,order=23):
    assert x>=0 and order%2==1
    return sum((-x)**k/factorial(k) for k in range(order+1))

u,v=F('0.123'),F('0.6')
assert 4*a*lower_exp(2*u+u*u/6)>c
assert v*v*lower_exp(2*v+v*v/6)>c*(v-a)
assert u-2*a-(2+u/3)*u*(u-a)>0
assert all(1/z-(2+a)+z/2 < 0 for z in (v,F(3)))
# Integrate Taylor's odd lower polynomial through u=3.
A3=sum(F((-1)**k*comb(k,i)*2**(k-i)*3**(k+i+1),
         factorial(k)*4**i*(k+i+1)) for k in range(24) for i in range(k+1))
assert A3>F('.451') and F('.451')**2>c*F('1.254')
assert F('1.254')**2>F(11,7)
print('Negative endpoint. Reciprocal density integral after rescaling below 807.')
print('The path inequality holds on all three ranges.')

s=F(1,500)
z=4+s
d=F('0.000051')
assert 4*m/(z*(1-5*m))<d and (z+b)*d<1
assert (1/z+d)/((1-m)*(1-(z+b)*d))<F('.26')
# An explicit lower estimate for the normalized opposite slope.
slope= m*lower_exp(4*b+b*b/2,131)*(1-(z+b)*s/2-F('.26')*m/s)
w=F('1.225e-15')
assert slope>w
print('Opposite slope, rounded down in units of 10^-24:',slope*10**24//1)

with redirect_stdout(StringIO()):
    env=run_path(str(Path(__file__).with_name('prices.py')))
B,p=env['Box'],env['p']
value=p*(1-1/(32*(1-w)))
endpoint=B('.238263763743146551385776690')
prior=B('.238263763743146554415218061101')
lower=B('.23826376374314652447923650184414661')
assert value < endpoint < prior
assert prior-endpoint>B('3.02944e-18')
assert endpoint-lower < B('2.690655e-17')
assert (prior-endpoint)/(prior-lower)>B('.10119')
print('Analytic upper bound',value.fmt(42))
print('Decrease of the printed upper endpoint',(prior-endpoint).fmt(39))
print('Width after the change',(endpoint-lower).fmt(39))
print('Fraction of old width removed',((prior-endpoint)/(prior-lower)).fmt(11))
