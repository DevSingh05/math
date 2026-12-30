"""Excluding smaller half-gaps beyond the fourth opening.

Keep beside GapGrid.json and the existing scripts AlignedSix.py, InnerBarrier.py,
FullBarrier.py. Run with assertions enabled using python-flint 0.9.0.
"""
from collections import Counter
from pathlib import Path
import json
from flint import arb as A, arb_series as J, ctx
from AlignedSix import asinc
from InnerBarrier import test
from FullBarrier import base, box, residual, lower, m

ctx.prec = 144
ctx.cap = 3
pi = A.pi()
xmax = A(".084")**2
a, b, c = A(".2515"), A(".2557"), A(".264")
g = A("2.75365")
r, s = A("2.82"), A("5.4")


def sym(e,y):
    x=e*e
    k=1-2*x*y
    st=((1-2*y)*(2-x*(1+2*y))).sqrt()/k
    ct=(1-x)/k
    sz=((1+e*st)/2).sqrt()
    cz=((1-e*st)/2).sqrt()
    h=4*y*(1-x*y)*sz/((1-(k*sz)**2).sqrt()+k*cz)
    cf=(1-(x*h)**2).sqrt()
    cb=cf*ct+x*h*e*st
    sb=e*h*ct-cf*st
    cd=2*(-sb*((1-x)/(2*(1+cb))).sqrt()).asin()
    d=(-e*sb/(2-2*x-cb)).atan()+(2*x*cd.sin()/(1-2*x*cd.cos())).atan()
    t=d+cd
    z=t.sin()/((1+d.cos()*cb+d.sin()*e*sb)/2).sqrt()
    return 2*z*asinc(x*z)+h*asinc(x*h)+pi-2*(h/2).asin()-2*t


def low(e,y):
    return sym(e,y)-g-r*(y-b)


def verify(f,x,y,w):
    stack=[(x,y,0)]
    count=depth=0
    while stack:
        x,y,d=stack.pop()
        try:
            v=f(x.mid(),y.mid())
            v+=f(J([x,1]),y)[1]*(x-x.mid())
            v+=f(x,J([y,1]))[1]*(y-y.mid())
            if v>0:
                count+=1
                depth=max(depth,d)
                continue
        except ValueError:
            pass
        assert d<32,(f.__name__,x,y)
        first=w*x.rad()>y.rad()
        n=x if first else y
        for h in [box(n.lower(),n.mid()),box(n.mid(),n.upper())]:
            stack.append((h,y,d+1) if first else (x,h,d+1))
    print(f.__name__,count,depth)


def moderate():
    for j in range(128):
        x=box(j,j+1)*xmax/128
        assert base(x,A("1.202"))[0]<a
        assert base(x,A("1.19"))[0]<b
        assert base(x,A("1.15"))[0]>c
    assert lower(xmax,b)>g and m>s
    verify(residual,box(0,xmax),box("1.18","1.19"),4)
    verify(low,box(0,".084"),box(a,b),1)
    k=A(".9958")
    p=A("1.202")
    z=(pi-p)/2
    q=(pi-A("1.29"))/2
    h=lambda x:(k*x.sin()).asin()
    d=pi/2-p+h(p)
    u=(z.tan()-(2*z-p).tan())/(p-z)
    v=(p.tan()-(pi/3).tan())/(p-pi/3)
    assert 2*z>p and 2*h(z)>pi/2 and d>p
    assert d.sin()*((d/2).tan()+(h(z)-d/2).tan())+2*u/v>2
    assert a*(1+k)/(2*h(q).cos())>A(".254")
    assert pi/2-A("1.29")<A(".281")
    assert pi/4-A(".15")/2<A(".73")
    stack=[(0,[(pi/3,p),(pi/3,A("1.29")),(A(0),A(".5"))])]
    cnt=Counter()
    depth=0
    while stack:
        d,row=stack.pop()
        hit=test(*(x for pair in row for x in pair))
        if hit!="split":
            depth=max(depth,d)
            cnt[hit]+=1
            continue
        assert d<44,(row,cnt)
        i=max(range(3),key=lambda j:float(row[j][1]-row[j][0])*(1,1,2)[j])
        l,t=row[i]
        mid=(l+t)/2
        for interval in [(l,mid),(mid,t)]:
            stack.append((d+1,row[:i]+[interval]+row[i+1:]))
    print("Moderate",sum(cnt.values()),depth,cnt)


def check(data,u,U,v,V):
    if data==0:
        assert v>pi/4-u/2 or V<u
        return 1,0,0
    if len(data)==3:
        if data[0]==1:
            m=(u+U)/2
            pieces=check(data[1],u,m,v,V),check(data[2],m,U,v,V)
        else:
            assert data[0]==2
            m=(v+V)/2
            pieces=check(data[1],u,U,v,m),check(data[2],u,U,m,V)
        (o,n,d),(o1,n1,d1)=pieces
        return o+o1,n+n1,max(d,d1)+1

    N=21
    assert len(data)==3*N+3 and all(type(z)==int and z>=0 for z in data)
    w=[A(z)/10**10 for z in data]
    i=(3*u+U)/4
    j=(v+V)/2
    angles=[-2*j*(10-t)/10 for t in range(10)]+[A(0)]
    angles+=[2*i+(pi-2*j-2*i)*t/10 for t in range(10)]
    assert len(angles)==N
    steps=[y-x for x,y in zip(angles,angles[1:]+[angles[0]+pi])]
    h=steps*2
    z=[A(0)]*(2*N)
    for t in range(2*N):
        p,q=h[t-1],h[t]
        assert p>0 and q>0 and p+q<pi
        z[t]-=(p/2).tan()+(q/2).tan()
        z[t]+=w[t%N]
        mu=w[N+t]
        z[t]+=mu*(1/p.tan()+1/q.tan())
        z[t-1]-=mu/p.sin()
        z[(t+1)%(2*N)]-=mu/q.sin()
    z[10]+=w[-3]
    z[N+11]+=w[-2]
    z[N]+=w[-1]
    assert U+V<pi/2 and 1-a<A(".75")
    C=c*(U+V).tan()
    e2=2*(C*(U-i)).max(A(".75")*(i-u))
    e3=2*(C*(V-j)).max(A(".75").min(c/v.tan())*(j-v))
    value=sum(w[:N])+w[-2]*e2+w[-1]*e3+sum(d.max(0) for d in [-t for t in z])
    for y,L in [(a,g+r*(a-b)),(b,g),(c,g+s*(c-b))]:
        assert value+sum(w[-3:])*y<L-A(".00004"),(u,U,v,V,y)
    return 0,1,0


if __name__=="__main__":
    if not __debug__:raise RuntimeError("Enable assertions")
    moderate()
    data=json.loads(Path(__file__).with_name("GapGrid.json").read_text())
    print("Cover",check(data,A(".15"),A(".281"),A(".15"),A(".73")))
