from Boundary import F,I,J,sq,f,Q,rt,count
from Strip import residual
def sign(R,s,g):
    j=(sq(R)-Q).sqrt()*R.inv()
    k=(1-sq(j)).sqrt()
    c=1-2*sq(j)
    W0=(2*sq(c)-1)*(sq(s)-sq(j)).sqrt()+4*sq(j)*k*c
    W=W0*g
    V=(sq(s)-sq(W)).sqrt()
    v=-k*W-j*V+f
    d=s-Q+v
    derivative=8*(V-j)*W+(k*V-j*W)*(1-sq((s-Q)*d.inv()))
    return derivative.l>0
def ep(R,s,g):
    A=residual(R,s,g,(f,Q,rt,J))
    L=3*((s+f)*J+(s-Q).sqrt())*(2*s-f)
    U=(sq(s)-Q).sqrt()*rt+2*s-f
    return (A-L*(1-U.inv())).r<0
if __name__=='__main__':
    R=I(54*F//100,J.r);s=I(2*F//3,75*F//100)
    print('angles',count(sign,[R,s,I(0,F)],(14,5,1)))
    print('endpoints',count(ep,[R,s,I(0,F)],(9,3,1)))
