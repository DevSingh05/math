"""A common-depth trial path and the reverse comparison. Run python3 -IB compare62.py."""
from fractions import Fraction as Q
from math import factorial, isqrt

if not __debug__:
    raise RuntimeError('Assertions required.')

def E(x,n):
    return sum((-x)**i/factorial(i) for i in range(n+1))

def ceil(a,b):
    return -((-a)//b)

# Write v(x)=sqrt(1-exp(x^2/2)/4000).
# The rational interval below encloses exp(x^2/2) at steps of 1/g.
g,L=20000,10**22
r=Q(87,1000)
l=u=L
time_lo=time_hi=cost_hi=0
for i in range(1,4*g+1):
    # Propagate exp(x^2/2) using 1/exp(-step).
    z=Q(2*i-1,2*g*g)
    # Use the fourth-order upper and fifth-order lower for exp(-step).
    t=1-z*(1-z/2*(1-z/3*(1-z/4)))
    a=t-z**5/120
    l=l*t.denominator//t.numerator
    u=ceil(u*a.denominator,a.numerator)
    assert 0<l<=u<4000*L
    # Lower and upper integers for 1/v in units of 1/L.
    lo=isqrt((4000*L**3)//(4000*L-l))
    hi=isqrt((4000*L**3)//(4000*L-u))+1
    if r*g<=i<4*g:
        time_lo+=lo
    if i>r*g:
        time_hi+=hi
        cost_hi+=hi-(2*hi*L)//(hi+L)
T0=Q(time_lo,L*g)
T1=Q(time_hi,L*g)
bound=Q(cost_hi,L*g*16000)
m=Q('.000063343')
assert Q('4.064')<T0<=T1<Q('4.065')
assert bound < m*(r-r**3/6)
assert E(Q('.16')**2/2,3)>Q('.98')
assert 1-1/(4000*E(Q('.16')**2/2,3))>Q('.99')**2
assert Q('.98')*Q('.99')>11*r
assert 1/E(Q('8.065')*Q('.065'),13)<1+11*Q('.065')

def G_upper(b):
    return E(4*b+b*b*Q(1,2),200)

limit=Q('1.431e-15')
assert m*G_upper(Q('4.064')) < limit
s=Q('.002')
z=4-s
v=m/(1-m)
d=Q('.000065')
assert 4*v/(z*(1-5*v))<d
assert (1/z+d)/(1-v)<Q('.26')
factor=(1+Q('.26')*v/s)/E(10*(s+d),7)
assert factor<Q('1.03')
assert m*G_upper(6)<limit
assert factor*limit<Q('1.48e-15')
print('Travel time in millionths, rounded outwards',int(T0*10**6),int(T1*10**6)+1)
print('Trial action divided by phi(0), upper in units of 10^-12',int(bound*10**12)+1)
print('Single-depth leaf contribution below 1.431e-15')
print('Single-depth mean opposite increment below 1.48e-15')
