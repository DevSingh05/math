"""Continuation from the zero of G(0). Run alongside Boundary.py and Loss.py."""
from Boundary import F,I,Q,f,sq,count
from Loss import test


def B(a,b=None):
    return I(a*F//10000,(a if b is None else b)*F//10000)


def edge(R,s,end):
    p=(sq(R)-Q).sqrt()
    j=p*R.inv()
    a,C=((1-j)*f).sqrt(),((1+j)*f).sqrt()
    z=C*(1-2*j) if end else I(0,0)
    w=(1-sq(z)).sqrt()
    b,c=a*w+C*z,C*w-a*z
    S,T=2*z*w,1-2*sq(z)
    V=(sq(s)-sq(R*c)).sqrt()
    X=V-R*b
    x,y=X*(b*T+c*S),X*(c*T-b*S)
    v=-2*S*X*(f*b+p*c)
    r=(sq(s)-sq(v-f)).sqrt()
    d=s-Q+v
    k=4-2*y+2*(x-p)*(f-v)*r.inv()-sq((s-Q)*d.inv())
    gx,gy=2*r+k*(x-p),k*(y+f)-2*v-1
    Xh=-R*X*c*f*V.inv()
    Gh=gx*(Xh*(b*T+c*S)+3*f*y)+gy*(Xh*(c*T-b*S)-3*f*x)
    G=sq(x-p+r)+sq(y-v)-4*sq(s-f)+sq(v)*d.inv()
    return G,Gh,z


def strip(a,b,c,d,e,h):
    box=[B(a,b),B(c,d)]
    print('Strip',a,b,c,d,flush=True)
    def lower(s):
        return edge(B(a),s,False)[0].l>0
    def upper(s):
        G,Gh,_=edge(B(b),s,False)
        return (G+B(0,h)*Gh).r<0
    def slopes(R,s):
        _,Gh,_=edge(R,s,False)
        _,Dh,z=edge(R,s,True)
        return z.r<B(e).l and Dh.r<0 and Dh.l>-B(540).l and Gh.r<B(540).l and (c<7300 or Gh.l>0)
    H=B(h)
    assert ((H*f)-sq(H*f)*(H*f)*I(6*F,6*F).inv()).l>B(e).l
    print('Lower',count(lower,[box[1]],(1,)),flush=True)
    print('Upper',count(upper,[box[1]],(1,)),flush=True)
    print('Slopes',count(slopes,box,(5,1)),flush=True)
    print('Family',count(test,box+[B(0,e),B(-2200,2200)],(1000,120,80,3)),flush=True)


if __name__=='__main__':
    strip(5635,5675,7300,7500,670,1350)
    strip(5615,5650,7150,7300,770,1550)
