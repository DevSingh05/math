"""Endpoint signs at fixed depth. Run beside Boundary.py and Limits.py."""
from Boundary import F,I,f,Q,rt,J,sq,count
from Limits import D


def last(t):
    """Sign after division by 1-2j at the terminal radius."""
    t=D(t,1)
    s=1-t
    q=s-f
    S=(sq(s)-Q).sqrt()
    A=((s-Q).sqrt()*f+S*q)*sq(s.inv())
    R=A.inv()*f
    j=(S*(s-Q).sqrt()-q*f)*sq(s.inv())
    B=(sq(s)-sq(j)).sqrt()
    X=B-R*(1-2*sq(j))
    P=(4*sq(j)+2*j-1)*X+(1+2*j)*(B+S).inv()*Q-R*(1+j)
    V=4*j*(1-2*sq(j))*X*R.inv()
    T=A*(1+2*j)*X
    W=P*R.inv()*(V+2*q)+(1-2*j)*sq(T)*(s-Q-(1-2*j)*T).inv()
    return W.x.r<0 or (t.x.l==0 and W.y.r<0)


def edges(t,b):
    """G(0)/t^2, G(H)/t^2 and G_h(H) at R = J - b*t^2."""
    s=1-t
    q=s-f
    R=-(sq(t)*b)+J
    p=(sq(R)-Q).sqrt()
    j=p*R.inv()
    S=(sq(s)-Q).sqrt()
    U=S*rt+2*s-f
    M=b*(R+J)*(p+f*J).inv()
    L=3*b*(R+J)*(2*sq(R)*(j+f)).inv()
    Y=S-p
    u=((1-j)*f).sqrt()
    W=(sq(s)-sq(R)*(1+j)*f).sqrt()
    X0=W-R*u
    Z=(1+j)*R*f*(R*(W+S).inv()-(u+j).inv())
    G0=(M*rt-U.inv())*(Y*rt+2*q)+L*(Z*(X0+Y+2*u*Y)+sq(Y)*(2*u+1).inv())
    B=(sq(s)-sq(j)).sqrt()
    c=1-2*sq(j)
    X=B-R*c
    P=(4*sq(j)+2*j-1)*X+(1+2*j)*(B+S).inv()*Q-R*(1+j)
    V=4*j*c*X*R.inv()
    T=(1+2*j)*X*R.inv()*f
    v=-(1-2*j)*T
    d=s-Q+v
    GH=(M+2*q*b-U.inv()*J+L*P)*R.inv()*(V+2*q)+sq(t*L*T)*d.inv()
    # Differentiate with respect to h first, then substitute h=H.
    cos5=(16*sq(sq(j))-20*sq(j)+5)*j
    neg_sin5=-(16*sq(sq(j))-12*sq(j)+1)*R.inv()*f
    x=X*cos5
    y=X*neg_sin5
    Xh=-X*j*f*B.inv()
    xh=Xh*cos5+3*y*f
    yh=Xh*neg_sin5-3*x*f
    l=p+X*j*(3-4*sq(j))
    K=4-2*y+2*(x-p)*(-v+f)*l.inv()-sq((s-Q)*d.inv())
    Gh=(2*l+K*(x-p))*xh+(K*(y+f)-2*v-1)*yh
    return G0,GH,Gh


def endpoint(t,b):
    g,e,h=edges(t,b)
    if e.l>0 or e.r<0:
        return True
    return g.r<0 and (h.l>0 if t.r<=22*F//100 else h.r<0)


def slope(t,b):
    g,e,h=edges(t,b)
    if e.l>0 or e.r<0:
        return True
    if h.l>0 or h.r<0:
        return g.r<0
    _,et,ht=edges(D(t,1),D(b))
    _,eb,hb=edges(D(t),D(b,1))
    return g.r<0 and (ht.y*eb.y-hb.y*et.y).r<0


def bracket():
    for depth,left,right,positive in (
        (229652188546650000,165281968580973655,165281968580973877,True),
        (229652188546670000,165281968580989864,165281968580990086,False)):
        t=I(depth,depth)
        assert edges(t,I(left,left))[1].r<0
        assert edges(t,I(right,right))[1].l>0
        h=edges(t,I(left,right))[2]
        assert h.l>0 if positive else h.r<0
        print('Critical test (units of 1/F)',depth,left,right,h.l,h.r)


if __name__=='__main__':
    print('Terminal',count(last,[I(0,F//4)],(1,)),flush=True)
    for a,c,check in ((0,22,endpoint),(22,24,slope),(24,25,endpoint)):
        print(a,c,count(check,[I(a*F//100,c*F//100),I(0,F//4)],(1,2)),flush=True)
    bracket()
