"""Outward-rounded checks for the signed directions and the overlap loss.

Usage: python3 -B Caps.py (standard library, Python >= 3.10).
Every endpoint is an integer in units of 10^(-14). No floating point.
"""
from math import isqrt
from functools import lru_cache
from collections import Counter

if not __debug__:
    raise SystemExit("Run with assertions enabled.")

S = 10**14

class I:
    def __init__(self, l, r=None):
        self.l, self.r = l, l if r is None else r
        assert type(l) is int and type(self.r) is int and l <= self.r

    def __neg__(self):
        return I(-self.r,-self.l)

    def __add__(self, other):
        b = box(other)
        return I(self.l+b.l,self.r+b.r)

    __radd__ = __add__

    def __sub__(self, b):
        return self + (-box(b))

    def __rsub__(self, b):
        return box(b) + (-self)

    def __mul__(self, other):
        b = box(other)
        m = (self.l*b.l,self.l*b.r,self.r*b.l,self.r*b.r)
        return I(min(m)//S,-(-max(m)//S))

    __rmul__ = __mul__

    def __truediv__(self, other):
        b = box(other)
        assert b.l > 0
        return self * I(S*S//b.r,-(-S*S//b.l))

    def __rtruediv__(self, b):
        return box(b)/self

    def __lt__(self, b):
        return self.r < box(b).l

    def __gt__(self, b):
        return self.l > box(b).r

    def __repr__(self):
        return f'[{self.l},{self.r}]/{S}'

def box(x):
    if isinstance(x,I):
        return x
    assert type(x) is int
    return I(x*S)

def lo(x):
    return I(x.l)

def hi(x):
    return I(x.r)

def sq(x):
    return I(0 if x.l <= 0 <= x.r else min(x.l*x.l,x.r*x.r)//S,
             -(-max(x.l*x.l,x.r*x.r)//S))

def root(x):
    x=box(x)
    return I(isqrt(x.l*S),isqrt(x.r*S)+1)

def split(x):
    mid=(x.l+x.r)//2
    assert x.l < mid < x.r
    return I(x.l,mid),I(mid,x.r)

def frac(a,b):
    return I(a*S//b,-(-a*S//b))

def atan_unit(n):
    a=sum(frac((-1)**j,n**(2*j+1)*(2*j+1)) for j in range(16))
    return I(a.l,(a+frac(1,n**33*33)).r)

pi=16*atan_unit(5)-4*atan_unit(239)
L=pi/3
r3=root(3)
X=frac(4755,10000)

@lru_cache(maxsize=50000)
def sin_point(x):
    assert 0 <= x <= 21*S//10
    a=b=x
    low=high=x
    for j in range(1,14):
        denom=S*S*(2*j)*(2*j+1)
        a,b = a*x*x//denom,-(-b*x*x//denom)
        if j%2:
            low -= b
            high -= a
        else:
            low += a
            high += b
            if j==12:
                top=high
    return I(low,top)

def sin(x):
    a,b=sin_point(x.l),sin_point(x.r)
    top=b.r if x<pi/2 else a.r if x>pi/2 else S
    return I(min(a.l,b.l),top)

def cos(x):
    return sin(pi/2-x)

@lru_cache(maxsize=50000)
def asin_hi(x):
    assert 0 <= x < sin_point(S).l
    a,b=0,S
    while a+1<b:
        m=(a+b)//2
        if sin_point(m).l>x:
            b=m
        else:
            a=m
    return I(b)

def radius(x,h):
    return (2*root(sq(h)-sq(x))+x/r3-root(1-sq(x)))/(4*h-2)

def given(x,h):
    a=radius(lo(x),hi(h))
    # cos(alpha) <= 1/(2 R^2) - 1
    y=hi(1/(2*sq(a))-1)
    w=3*y/(1+y)
    p=hi(x)/lo(h)
    v=w*hi(x)
    return root(1-sq(p))*root(1-sq(v))-p*v > y

def cores():
    counts=Counter()
    todo=[(I(15*S//100,X.r),I(S,3*S//2),0)]
    while todo:
        x,h,k=todo.pop()
        if given(x,h):
            counts[k]+=1
            continue
        assert k<28,(x,h)
        if k%2:
            todo.extend((x,j,k+1) for j in split(h))
        else:
            todo.extend((j,h,k+1) for j in split(x))
    return counts

@lru_cache(maxsize=20000)
def xmax(a):
    upper=hi(1/(2*cos(I(a)/2)))
    def too_large(z):
        return radius(I(z),frac(3,2))>upper
    if not too_large(X.r):
        return X
    l,r=0,X.r
    while l+1<r:
        m=(l+r)//2
        if too_large(m):
            r=m
        else:
            l=m
    return I(r)

Z=frac(246,100)
def patch(a,b):
    # alpha = a, b = twice the fraction of excess angle on the middle gap.
    if a.l > L.r:
        return True
    v=I(a.l,min(a.r,L.r))
    corners=[x+(pi-3*x)*z/2 for x in (lo(v),hi(v)) for z in (lo(b),hi(b))]
    e2=I(min(x.l for x in corners),max(x.r for x in corners))
    corners=[pi-2*x-(pi-3*x)*z/2 for x in (lo(v),hi(v)) for z in (lo(b),hi(b))]
    e3=I(min(x.l for x in corners),max(x.r for x in corners))
    angles=(v,e2,e3)
    y=[sin(i) for i in angles]
    w=[3*i/sum(y) for i in y]
    x=xmax(v.r)
    z=[x*I(min(i.r,3*S//2)) for i in w]
    if max(i.r for i in z) >= 64*S//100:
        return False
    u=max(z,key=lambda s:s.r)
    speed=u/root(1-sq(u))
    t=[asin_hi(i.r) for i in z]
    o=[I(max(0,(sum(t)-t[i]-angles[i]).r)) for i in range(3)]
    O=sum(o)
    if not O<frac(1,5):
        return False
    k=frac(1,2)
    a1=box(0)
    a2=box(0)
    if O.r>0:
        diff=[i-1 for i in w]
        U=sum(sq(d) for d in diff)
        if U.l<=0:
            return False
        zeta=1+4*diff[0]*diff[1]*diff[2]/U
        k=I(max(S//2,zeta.l))
        a1=sq(O)/(sq(x)*U)
        a2=2*sum(sq(i)*i for i in o)/(3*sq(x)*U)
    b1=frac(8,3)*sq(1/root(1-sq(u))-1)
    lower=4*r3*k+32*x/9-4*speed-a2-2*I(max(a1.r,b1.r))/Z
    return lower > frac(3,5)

def overlaps():
    todo=[(I(56*S//100,L.r),I(0,S),0)]
    counts=Counter()
    while todo:
        a,b,k=todo.pop()
        if patch(a,b):
            counts[k]+=1
            continue
        assert k<40,(a,b)
        if (a.r-a.l)*5 > b.r-b.l:
            todo.extend((j,b,k+1) for j in split(a))
        else:
            todo.extend((a,j,k+1) for j in split(b))
    return counts

if __name__=='__main__':
    assert pi-6*(asin_hi(X.r)-X*root(1-sq(X)))+16*sq(X)*X/3-2*r3*sq(X)>Z
    assert radius(X,frac(3,2))>frac(14,25)
    assert 2*radius(frac(15,100),frac(3,2))*cos(frac(28,100))>1
    for method in (cores,overlaps):
        counts=method()
        print(method.__name__,sum(counts.values()),max(counts),flush=True)
