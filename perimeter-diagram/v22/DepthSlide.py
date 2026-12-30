"""Decreasing cap value along the change of depth. Use python-flint 0.9.0."""
from CapLast import A,J,I,pi,ctx,Cap,test,mapbox,outside
from AlignedSix import base,geometry
ctx.prec=120
ctx.cap=3

def capdiff(e,y,q,merger):
    # Work at fixed physical tilt for the first step.
    E=J([e,1])
    Y=J([y,A('2.02')*e*(1-2*y)/(1-A('2.02')*e*e)])
    x=E*E
    k=1-2*x*Y
    st=((1-2*Y)*(2-x*(1+2*Y))).sqrt()/k
    ct=(1-x)/k
    t=(E*st).asin()
    w=(pi/2+t-q)/2
    v=w+q
    def g(z):
        sz=z.sin()
        ll=(1-(k*sz)**2).sqrt()
        u=2*Y*(1-x*Y)*sz/(ll+k*z.cos())
        return u, u/(ll*sz)
    def side(u):
        cf=(1-4*x*x*u*u).sqrt()
        l=2*E*u*ct-st*cf
        h=cf*ct+2*x*E*u*st
        D=(x+2*Y-4*x*Y)/k+(1-x)*(2*E*u*st-4*x*u*u*ct/(1+cf))
        s=(1-D*D).sqrt(); f=2-2*x-h
        K=1-4*x*D+4*x*x
        sc=(-(D-2*x)*E*l+s*f)/K
        cc=((D-2*x)*f+E*s*l)/K
        n=2*E*sc-l
        c=f+2*x*cc
        ch=((1+c*h+x*n*l)/2).sqrt()
        r=sc/ch
        g0=x[0]*r[0]
        assert 0<g0.upper() and abs(g0)<A('.02')
        Dm=r[1]/(1-g0*g0).sqrt()+2*e**3*r[0]**3*I(0,'.34')
        return r,cc,sc,Dm
    am,km=g(w)
    rm,cm,sm,Mm=side(am)
    hf=((1+(1-4*x*x*am*am).sqrt())/2).sqrt()
    ci=(1-x*x).sqrt()
    ca=(1-x*x*rm*rm).sqrt()
    h=(ca*ci+x*x*rm)*am/hf+hf*(ca-rm*ci)
    rp,cp,sp,Mp=side(h*(1-x*x*h*h).sqrt())
    theta=q+(2*x*am).asin()
    delta=cm[0].asin()-theta[0]
    assert delta>-A('.01') and delta < A('.8') and sm[0]>0 and sp[0]>0
    L=2*(1+2*x[0])*(delta/2).sin()**2/(1-4*x[0]*delta.cos()+4*x[0]**2)
    # derivative of W, omitting the nonpositive gamma correction
    out=Mm+Mp+cp[1]/sp[0]+(1-2*L)*cm[1]/sm[0]+2*L*theta[1]
    if not merger:return out
    ap,kp=g(v)
    hp=((1+(1-4*x*x*ap*ap).sqrt())/2).sqrt()
    sn=(ap*hf/hp+am*hp/hf)/2
    m=q+t+x.asin()-sn.asin()-(3*(2*x*ap).asin()-(2*x*am).asin())/2
    cq=(1-4*x[0]**2*sn[0]**2).sqrt()/(1-sn[0]**2).sqrt()
    mq=1-cq*(kp[0]-km[0])/4-x[0]*(3*kp[0]+km[0])/2
    assert mq>0
    return out, -m[1]/mq

def check(e,v,w):
    e,Y,Q=mapbox(e,v,w)
    if outside(e,Y):return 'out'
    z=Cap(e,Y,Q).five(False)
    if z.S<0 or z.de<0 or z.F>0 or (z.S>0 and z.F<0):return 'off'
    if z.S.contains(0):
        if w>A('4.5'):return 'off' if not z.F.contains(0) else ('ok' if capdiff(e,e*Y,z.q,False)<-A('.03') else 1)
        a,b=capdiff(e,e*Y,z.q,True)
        if not a+b*e**2*z.F < -A('.03'):return 2
        if z.F.contains(0) and not a<-A('.03'):return 3
    else:
        if not capdiff(e,e*Y,z.q,False)<-A('.03'):return 4
    return 'ok'

def aligned(e,y):
    v=base(e,y)
    if v is None:return 1
    t=geometry(e,y,v,3)
    if t[1]<0:return 'off'
    s=geometry(J([e,1]),y,v,3)[2][1]
    return 'ok' if s+A('2.02')*e*(1-2*y)/(1-A('2.02')*e*e)*t[3]<-A('.03') else 2

if __name__=='__main__':
    if not __debug__:raise RuntimeError("Enable assertions")
    assert ctx.prec==120 and ctx.cap==3
    for i in range(12):
        print(i,test(check,[I(A('.007')*i,A('.007')*(i+1)),I('1.18','5.68'),I('0','10.5')],[65,2,1]),flush=True)
    print('aligned',test(aligned,[I(0,'.084'),I(0,'.267')],[1,1]))
