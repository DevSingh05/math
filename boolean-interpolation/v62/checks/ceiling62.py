"""One-dimensional upper certificate for distributions of stopping depths."""
from fractions import Fraction as Q
from math import isqrt

if not __debug__:
    raise RuntimeError('Assertions required.')

def exp_neg(x,n):
    value=1
    for i in range(n,0,-1):
        value=1-x*value/i
    return value

g=2000
steps=512
L=10**22
m=Q('.000063343')
# Lower and upper bounds on exp(t^2/2) at the mesh points.
lower=[L]
upper=[L]
for i in range(1,4*g+1):
    x=Q(2*i-1,2*g*g)
    a=exp_neg(x,5)
    b=exp_neg(x,6)
    lower.append(lower[-1]*b.denominator//b.numerator)
    upper.append(-((-upper[-1]*a.denominator)//a.numerator))

def time(i,above):
    A=4*m.numerator*i
    B=m.denominator*steps
    total=0
    for v in (upper[1:] if above else lower[:-1]):
        assert B*L>A*v
        total+=isqrt(B*L**3//(B*L-A*v))+int(above)-L
    return Q(total,L*g)

assert time(steps,True)<Q('.16')
assert 1-3*m>Q('.9998')
def reward(t):
    return exp_neg(4*t+t*t/2,160)
s=Q(0)
for i in range(steps):
    # Round the displacement down to shorten the Taylor arithmetic.
    h=Q(int(time(i,False)*10**7),10**7)
    s+=exp_neg(8*h+h*h/2,24)
V=m*exp_neg(Q(24),160)*s/steps
gap=m*Q('.16')**3/6
bound=V/Q('.9998')+8*gap*reward(Q(4))
assert bound<Q('1.52e-15')
actual=Q('1.03')*(bound+m*reward(Q(6)))
assert actual<Q('1.566e-15')
for label,value in [('Dominating comparison',V),('Leaf gain',bound),('Mean increment',actual)]:
    print(label,'upper ceiling in units of 10^-24',int(value*10**24)+1)
assert Q('.16')*Q('.000037')<Q('.000063')*(Q('.16')-Q('.066'))
assert ((Q('8.42')**2-16)/2)==Q('27.4482')
assert exp_neg(Q('27.4482'),151)>Q('1e-12')
assert Q('.1')*Q('7.9')*Q('.000037')**2*Q('1e-12')>Q('1e-21')
print('Additional increment over the best leaf contribution exceeds 10^-21')
