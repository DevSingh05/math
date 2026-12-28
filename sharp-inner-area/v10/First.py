"""Checks for the first change at depths from one quarter to one third.
Run python3 -B First.py beside Uniform.py and TieBrackets.py."""
from Uniform import I, S, interval, root, asin, half, sqrt3, equilateral, F, param_x, B, C

if not __debug__:
    raise SystemExit("Enable assertions.")

def point(n):
    return interval(n)/100000

def rho(s):
    return equilateral(s,(s-half)/2)

def cap(n):
    r = rho(point(n))
    if n <= 70000:
        r = point(54640)+(point(n)-point(66600))*interval('.225')
    return (r.r*100000+S-1)//S

def isolate(f,a,b,count):
    lo,hi=a.l,b.r
    for _ in range(count):
        m=(lo+hi)//2
        if f(I(m,m)).l>0:
            hi=m
        else:
            lo=m
    assert f(I(lo,lo)).r<0<f(I(hi,hi)).l
    return I(lo,hi)

R0=point(54000)
d0,d1=point(6000),point(12200)
def parameters(R,s,count=24):
    d=isolate(lambda z:F(R,s,z),d0,d1,count)
    e=(s-half)/2
    y=e if (rho(s)-R).r<0 else isolate(lambda y:equilateral(s,y)-R,interval(0),e,count)
    return d,param_x(s,d),y

def gap(R,s,count=50):
    assert (rho(s)-R).l>0
    q,p=s-half,root(R*R-half*half)
    d,x,y=parameters(R,s,count)
    k=root(d*(2*q-d))
    e,c=asin(2*x/s),asin(x/q)
    gamma,delta=asin(root(d/(2*q))),asin(k/root(s*s-d))
    U=s*s*(e+2*delta)-2*q*q*(2*gamma+c)-2*x*(R+p)-k
    E=3*s*s*asin(2*y/s)-6*q*q*asin(y/q)-6*R*y
    return U-E

def signs():
    dr,ds,upper=[],[],[]
    assert F(R0,point(66600),d0).r<0<F(point(56280),point(75000),d1).l
    assert gap(R0,point(66600)).r<0
    for n in range(66600,75000,100):
        a,b=point(n),point(n+100)
        r=point((rho(b).r*100000+S-1)//S)
        assert r.r<=point(56280).l
        assert F(r,b,min([d1,(a-half)/2],key=lambda z:z.r)).l>0
        last=point(cap(n+100))
        if n<70000:
            assert (rho(a)-last).l>0
            w=gap(point(54640)+(a-point(66600))*interval('.225'),b)
        else:
            w=gap(rho(a),b)
        upper.append(w.l)
        assert gap(rho(b)-point(400),a).r<0 and gap(point(54500),a).r<0
        assert w.l>0,(n,w.bounds(9))
        strips=30
        for i in range(strips):
            u=R0+(r-R0)*i/strips
            v=R0+(r-R0)*(i+1)/strips
            d,x,y=parameters(u,a)
            _,X,Y=parameters(v,b)
            dr.append((12*y-4*X*(1+u/root(u*u-half*half))).l)
            ds.append((2*(3*B(a,Y)-B(b,x)-2*C(b,d))).r)
    assert min(dr)>point(800).r and max(ds)<-point(700).r
    assert min(upper)>interval('.000006').r
    print(len(dr),min(dr)*10**6//S,-(-max(ds)*10**6//S),min(upper)*10**6//S)

def examples():
    for s,n in [(interval(2)/3,546192759451281136373488),
                (point(67000),546966996254298401802491),
                (point(70000),553406279681108484538036),
                (point(72000),557175067175559897319405),
                (point(73000),558906488980901950757422),
                (point(74000),560538766404675998690676)]:
        L,H=gap(interval(n)/10**24,s,130),gap(interval(n+1)/10**24,s,130)
        assert L.r<0<H.l
        print("s",s.bounds(5),"R",n,n+1,"units of 1e-24",L.bounds(32),H.bounds(32))

if __name__=='__main__':
    signs()
    examples()
