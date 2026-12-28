"""Depths [1/4, 1/3]. Run beside the v8 Boundary.py and Limits.py."""
from Boundary import I,F,J,f,sq,count,Q
from Limits import test,D

def signs(R,s,g):
    E,L,d=test(D(R,1),D(s),g)
    return E.x.r<0 and L.y.r<0 and d.x.l>0

def concave(R,s,g):
    # Angles b=(a+h)/2 and b+h. Input g=sin(h/2)/sin(H/2).
    p=(sq(R)-Q).sqrt()
    j=p*R.inv()
    c=((1+j)*f).sqrt()
    a=((1-j)*f).sqrt()
    z0=c*(1-2*j)*g
    w0=(1-sq(z0)).sqrt()
    z,w=2*z0*w0,1-2*sq(z0)
    b,C=a*w0+c*z0,c*w0-a*z0
    B,U=b*w+C*z,C*w-b*z
    V=(sq(s)-sq(R*C)).sqrt()
    X=V-R*b
    m=R*C*f*V.inv()
    X1=-m*X
    X2=X*(sq(m)+R*b*Q*V.inv()+sq(m)*R*b*V.inv())
    x,y=X*B,X*U
    x1,y1=X1*B+3*f*y,X1*U-3*f*x
    x2,y2=X2*B+3*X1*U-9*Q*x,X2*U-3*X1*B-9*Q*y
    T=b*f+p*C
    T1=(C*f-p*b)*f
    v=-2*z*X*T
    v1=-2*(w*X*T+z*(X1*T+X*T1))
    v2=-2*(2*w*(X1*T+X*T1)+z*((X2-5*Q*X)*T+2*X1*T1))
    l=(sq(s)-sq(v-f)).sqrt()
    d=s-Q+v
    u=p-l
    u1=(v-f)*v1*l.inv()
    u2=(sq(v1)+sq(u1)+(v-f)*v2)*l.inv()
    G2=2*(sq(x1-u1)+sq(y1-v1)+(x-u)*(x2-u2)+(y-v)*(y2-v2))
    G2=G2+(1-sq((s-Q)*d.inv()))*v2+2*sq((s-Q)*d.inv()*v1)*d.inv()
    return G2.r<0

if __name__=='__main__':
    box=[I(54*F//100,J.r),I(2*F//3,3*F//4),I(0,F)]
    for fn in concave,signs:
        print(fn.__name__,count(fn,box,(35,4,1)),flush=True)
