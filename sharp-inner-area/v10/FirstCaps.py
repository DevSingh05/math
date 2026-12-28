"""Outward checks for 3/2 <= b <= 2. Run python3 -B FirstCaps.py
beside Caps.py. The larger sine domain covers gaps up to pi-.74.
"""
from functools import lru_cache
from collections import Counter
from Caps import I, S, pi, L, r3, root, sq, frac, hi, lo, split, radius, given, box

if not __debug__:
    raise SystemExit("Enable assertions.")

X=frac(415,1000)

@lru_cache(maxsize=50000)
def sin_point(x):
    assert 0 <= x <= 25*S//10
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
    todo=[(I(10*S//100,X.r),I(3*S//2,2*S),0)]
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
        return radius(I(z),frac(2,1))>upper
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

Z=frac(225,100)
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
    if not O<frac(3,10):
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
    lower=4*r3*k+8*x/3-4*speed-a2-2*I(max(a1.r,b1.r))/Z
    return lower > frac(1,20)

def overlaps():
    todo=[(I(37*S//100,L.r),I(0,S),0)]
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
    assert pi-6*(asin_hi(X.r)-X*root(1-sq(X)))+4*sq(X)*X-2*r3*sq(X)>Z
    assert radius(X,frac(2,1))>frac(54,100)
    assert 2*radius(frac(10,100),frac(2,1))*cos(frac(185,1000))>1
    for method in (cores,overlaps):
        counts=method()
        print(method.__name__,sum(counts.values()),max(counts),flush=True)
