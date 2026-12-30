"""Full versus cut after the fourth opening. Use python-flint 0.9.0."""
import Curve
from AlignedSix import A,J,ctx,pi,I,cut,at,full,geometry,asinc
ctx.cap=4
ctx.prec=128

def regular(x,f):
    if not isinstance(f,J):
        return f*asinc(x*f)
    v = J([f[1],2*f[2],3*f[3]])/(1-(x*f)**2).sqrt()
    return J([f[0]*asinc(x*f[0]),v[0],v[1]/2,v[2]/3])

def symmetric(e,y):
    x=e*e
    k=1-2*x*y
    st=((1-2*y)*(2-x*(1+2*y))).sqrt()/k
    ct=(1-x)/k
    sz=((1+e*st)/2).sqrt()
    cz=((1-e*st)/2).sqrt()
    g=4*y*(1-x*y)*sz/((1-(k*sz)**2).sqrt()+k*cz)
    cf=(1-(x*g)**2).sqrt()
    cb=cf*ct+x*g*e*st
    sb=e*g*ct-cf*st
    cd=2*(-sb*((1-x)/(2*(1+cb))).sqrt()).asin()
    d=(-e*sb/(2-2*x-cb)).atan()+(2*x*cd.sin()/(1-2*x*cd.cos())).atan()
    c=d+cd
    m=c.sin()/((1+d.cos()*cb+d.sin()*e*sb)/2).sqrt()
    return 2*regular(x,m)+regular(x,g)+pi-2*(g/2).asin()-2*c

def model(e,p):
    y,_=full(e,p)
    x=e*e
    k=1-2*x*y
    z=(pi-p)/2
    h=4*y*(1-x*y)*z.sin()/((1-(k*z.sin())**2).sqrt()+k*z.cos())
    return y,2*asinc(x)+regular(x,h)

def drv(e,p):
    y,f=model(e,J([p,1]))
    a=f[1]/y[1]
    b=(f[2]-a*y[2])/y[1]**2
    c=(f[3]-a*y[3]-2*b*y[1]*y[2])/y[1]**3
    g=symmetric(e,J([y[0],1]))
    return y[0],y[1],g[1]-a, 2*(g[2]-b), 6*(g[3]-c)

def pfrom(e,y):
    p=A('1.18')
    for _ in range(6):
        z=full(e,J([p,1]))[0]
        p=(p-(z[0]-y)/z[1]).mid()
    return p


def certcurv(e,p):
    if p.lower()>pi/2 - A('1.2')*e.lower():
        return True
    y,l,_,_,c=drv(e,p)
    return y>A('.26') or (l<0 and c<0)

def refine(f,args,scale,depth=0):
    try:
        if f(*args):return 1,depth
    except (AssertionError,ZeroDivisionError,ValueError):
        pass
    if depth>=34:raise RuntimeError(f.__name__,args)
    j=max(range(len(args)),key=lambda i:float(scale[i]*args[i].rad()))
    (a,h),(b,l)=[refine(f,args[:j]+[v]+args[j+1:],scale,depth+1) for v in cut(args[j])]
    return a+b,max(h,l)


def floorcheck(e):
    p=A('1.204')
    if not full(e,p)[0]<A('.249'):return False
    y,P=full(e,J([p,1]))
    # P_f'' positive on the relevant arc
    return P[1]/y[1]>A('4.88')

def top(e,y,v):
    g,_,s,_=geometry(e,y,v,2)
    return not g.contains(0) or s<A("2.87")

def fives(e,y,q):
    Curve.geom(e,y,A('1.18'),q,'strip')
    test=Curve.geom(e,J([y,1]),A('1.18'),q)
    return test[3][0]>0 and test[5][1]<A('2.87')

def cutoff(e, larger=False):
    if larger:
        xi,a,_,_=at(e,0)
        q=geometry(e,a[0],xi[1],3)[4]
        if not A('.26')<q<A('.275'):return False
    a,y,_,_=at(e,1)
    d=y[0]-A('.006')
    m=pfrom(e.mid(), d.mid())
    p=I('1.15','1.205')
    for _ in range(4):
        bot=full(e,J([p,1]))[0][1]
        p=m+(d-full(e,m)[0])/bot
    if not A('1.15') < p < A('1.205'):return False
    return symmetric(e,d)-full(e,p)[1]>A('.012')



if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError('Enable assertions')
    ep=A('.08')
    assert at(ep,1,[A('1e-20')]*2)[1][0]-at(ep,0,[A('1e-20')]*2)[1][0]>A('.006')
    assert at(A('.084'),0,[A('1e-20')]*2)[1][0]<A('.256')
    print('Full slope',refine(floorcheck,[I('0','.084')],[1]),flush=True)
    print('Aligned slope',refine(top,[I(0,'.084'),I('.249','.265'),I('1.58','3.27')],[1,4,.2]),flush=True)
    print('Frozen tilt',refine(fives,[I('.08','.084'),I('.249','.256'),I('.26','.275')],[12,1,.17]),flush=True)
    print('Inner end',refine(cutoff,[I('0','.08')],[1]),flush=True)
    print('Outer end',refine(lambda e: cutoff(e,True),[I('.08','.084')],[1]),flush=True)
    print('Third derivative',refine(certcurv,[I(0,'.084'),I('1.15',pi/2)],[6,1]))
