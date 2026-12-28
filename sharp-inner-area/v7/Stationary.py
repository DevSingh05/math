"""Bounds for the stationary isosceles family. Run alongside Boundary.py."""
from Boundary import I,F,f,Q,J,rt,sq,count

def b(a,z=None):
    return I(a*F//10000,(a if z is None else z)*F//10000)
def pos(*x): return all(i.l>0 for i in x)
def bound(R,s):
    q=s-f
    w=(s-Q).sqrt()
    rho=w-q*J
    p=(sq(R)-Q).sqrt()
    Z=w*q.inv()
    B=4*Z.inv()-2*J
    Hu=3*b(1250)-B*J*b(8125)+J*Z.inv()
    Hx=1+f+B*Q*J-J*Z.inv()
    a=q*(J*Z.inv()+(J*Z.inv()-1)*Hu*Hx.inv())
    a=I(max(0,a.l),max(0,a.r))
    M=(J+R)*(p+J*f).inv()
    N=3*((s+f)*J+w)
    return rho,N*(1+2*a*M), 2*a*M*sq(1-s)*N.inv()

def height(R,s):
    rho,L,delta=bound(R,s)
    if (rho-R).l>0: return True
    return pos(b(5)-delta)

def geom(R,s,B,d):
    q=s-f
    p=(sq(R)-sq(B)).sqrt()
    D=sq(s)-d
    l=(D-sq(B)-sq(q))*(2*B).inv()
    z=(sq(q)-sq(l)).sqrt()
    x=z*(d*D.inv()).sqrt()
    u=(B+l)*x*z.inv()
    W=(sq(s)-4*sq(x)).sqrt()
    Y=(sq(q)-sq(x)).sqrt()
    S=sq(s)*(d*D).inv()
    L=l*(B*sq(z)).inv()
    xd=x*(S+L)*f
    xb=x*L*(B+l)
    val=u+W-Y-R-p
    Fd=(1-2*x*xd)*(2*u).inv()+x*xd*(Y.inv()-4*W.inv())
    Fb=-l*x*(B*z).inv()+x*xb*(Y.inv()-4*W.inv())+B*p.inv()
    comb=L*(B+l)-u*(S+L)*B*p.inv()+2*u*Fd*R*B*(sq(p)*(R+p)).inv()
    return val, Fd,Fb,comb

def slope(R,s,B,d):
    q=s-f
    if (d-sq(s)*Q).l>0:return True
    rho=(s-Q).sqrt()-q*J
    if pos(rho-R) or pos(R-rho-b(5)):return True
    val,Fd,Fb,comb=geom(R,s,B,d)
    return pos(Fd,Fb,-comb)

def ends(s):
    q=s-f
    rho=(s-Q).sqrt()-q*J
    return pos(-geom(rho,s,f,b(1350))[0],geom(rho+b(5),s,f,q*f)[0])

def unit(s,c):
    q=s-f
    d=sq(s*c)
    h=(1-sq(c)).sqrt()
    Z=(s-d)*h.inv()
    x=d*((2*q-d)*(sq(s)-d).inv()).sqrt()
    W=(sq(s)-4*sq(x)).sqrt()
    Y=(sq(q)-sq(x)).sqrt()
    return Z*c+W-Y-(1+c)*f*h.inv()

def unitdec(s,c):
    q=s-f
    d=sq(s*c)
    h=(1-sq(c)).sqrt()
    D=sq(s)-d
    A=2*q-d
    x=d*(A*D.inv()).sqrt()
    u=(s-d)*c*h.inv()
    W=(sq(s)-4*sq(x)).sqrt()
    Y=(sq(q)-sq(x)).sqrt()
    xd=(A*D.inv()).sqrt()*(1-d*sq(1-s)*(2*A*D).inv())
    Fd=(1-2*x*xd)*(2*u).inv()+x*xd*(Y.inv()-4*W.inv())
    return pos((1+c)*f-2*sq(s)*c*h*sq(h)*Fd)

if __name__=='__main__':
    R=b(5677,5774)
    s=b(7940,10000)
    sn=b(7940,8200)
    print('height',count(height,[R,sn],(5,1)),flush=True)
    print('unit decreasing',count(unitdec,[s,b(4700,5000)],(1,4)),flush=True)
    print('ends',count(ends,[sn],(1,)),flush=True)
    print('slope',count(slope,[b(5677,5708),sn,b(4900,5000),b(1350,1681)],(1,1,5,1)),flush=True)
