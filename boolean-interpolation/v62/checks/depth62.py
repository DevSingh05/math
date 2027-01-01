"""Rational certification of the stopping depths and Gaussian action. Run python3 -IB depth62.py."""
from fractions import Fraction as Q
from math import isqrt

if not __debug__:
    raise RuntimeError('Keep assertions enabled.')

def ceil(a,b):
    return -((-a)//b)

def series(x,n):
    term=y=Q(1)
    for i in range(1,n+1):
        term=term*(-x)/i
        y+=term
    return y

# Enclose the density on the mesh by the exponential ratio between neighbors.
L=10**24
g=2000
m=Q(63,10**6)
v=m/(1-m)
nsteps=512
def atan(q,n):
    return sum(Q((-1)**i,(2*i+1)*q**(2*i+1)) for i in range(n+1))

pl=16*atan(5,17)-4*atan(239,16)
ph=16*atan(5,16)-4*atan(239,17)
lo=[398942280401432677939946]
hi=[lo[0]+1]
assert 2*lo[0]**2*ph<L**2<2*hi[0]**2*pl
for i in range(1,52*g//10+1):
    x=Q(2*i-1,2*g*g)
    e=series(x,7)
    f=series(x,8)
    lo.append(lo[-1]*e.numerator//e.denominator)
    hi.append(ceil(hi[-1]*f.numerator,f.denominator))

def c_high(i):
    return ceil(hi[0]*v.numerator*i,v.denominator*nsteps)

assert 4*c_high(nsteps)<lo[407*g//100]
def reciprocal_root(a,c):
    # ceil(L / sqrt(1-4c/a)) via integer comparison
    return isqrt((L**2*a)//(a-4*c))+1

def upper_integrals(c):
    # Right endpoints on [0,4] and [0,.16] separately.
    # Use the same inverse square root bound for 2/(1+sqrt).
    h=I=0
    for i in range(1,4*g+1):
        a=lo[i]
        y=reciprocal_root(a,c)
        f=2 if i<=16*g//100 else 1
        h+=f*(y-L)
        I+=f*(ceil(2*y*L,y+L)-L)
    return h,I

hs=[]
for i in range(1,nsteps+1):
    h,I=upper_integrals(c_high(i))
    hs.append(Q(ceil(h*10**9,g*L),10**9))
assert hs==sorted(hs) and hs[-1]==Q(".153524435")
assert Q(I,g*L)<Q('.066')
print('Atoms',nsteps,'maximum extra depth',hs[-1])
print('Integral I at the largest price, upper in units of 10^-9',ceil(I*10**9,g*L))
# For a minimum in [-r-.01,-r] use c slightly below phi(r+.01)/4.
margin=None
for cent in range(407,520):
    start=cent*g//100
    stop=(cent+1)*g//100
    c=lo[stop]//4
    assert c<=v*lo[0] and 4*c<=lo[stop]
    bonus=sum(isqrt(a*(a-4*c)) for a in lo[4*g+1:start+1])
    assert v*hi[4*g]<c
    loss=sum(max(0,v.numerator*a-v.denominator*c) for a in hi[:4*g])
    gap=Q(bonus,g*L)-Q(loss,g*L*v.denominator)-Q('.066')*Q(c,L)
    assert gap>Q("1.50e-7"),cent
    margin=gap if margin is None else min(gap,margin)
print('Turning paths, minimum certified margin in units of 10^-12',int(margin*10**12))
outside=Q(sum(lo[4*g+1:52*g//10+1]),L*g)
assert outside-v/2>Q("3.6e-8")
print('Deep paths, excess in units of 10^-12',int((outside-v/2)*10**12))
w=m*series(Q(24),161)*sum(series(8*u+u*u/2,25) for u in hs)/nsteps
print('Certified opposite increment, rounded down in units of 10^-24',int(w*10**24))

target=Q('1.492267e-15')
assert w>target
# A single depth 4+h. J = integral_0^4 exp(u^2/2) du.
from math import factorial
terms=[Q(4*8**i,(2*i+1)*factorial(i)) for i in range(31)]
assert sum(terms)>805 and sum(terms[:-1])+terms[-1]/(1-Q(8,31))<807
assert 2*(1/series(Q(8),120)-1)/807-4>Q('3.38')
h=Q('.061')
assert h/805/series(Q(8),65)<1
M=Q('.000063343')
from contextlib import redirect_stdout
from io import StringIO
from runpy import run_path
from pathlib import Path
with redirect_stdout(StringIO()):
    env=run_path(str(Path(__file__).with_name('prices.py')))
B,p,R=(env[k] for k in ('Box','p','R'))
assert B(m)<2*R<B(M)
factor=1-Q('3.38')/8*(1-series(8*h,26))
ceiling=Q('1.48e-15')
assert series(Q(24)+8*h,160)*max(M,h*factor/(805*(1-h*h/6))) < ceiling
assert 1/h-8-8*Q('3.38')/(8-Q('3.38'))>0
print('Single-depth path ceiling below 1.48e-15')
old=B('.238263763743146551385776690')
lower=B('.23826376374314652447923650184414661')
new=p*(1-1/(32*(1-B(target))))
upper=B('.238263763743146549331581808')
assert new<upper and old-upper>B('2.05419e-18')
assert upper-lower<B('2.485235e-17')
assert (old-upper)/(old-lower)>B('.0763455')
print('Tree upper expression',new.fmt(42))
print('Width relative to the printed lower bound',(upper-lower).fmt(42))
print('Fraction of the previous interval removed',((old-upper)/(old-lower)).fmt(11))
w_up=m*series(Q(24),160)*sum(series(8*u+u*u/2,26) for u in hs)/nsteps
assert w_up<Q('1.493e-15') and Q('1.03')*w_up<Q('1.538e-15')
print('Upper on the 512-atom leaf contribution below 1.493e-15')
