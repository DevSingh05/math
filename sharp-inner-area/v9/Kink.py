"""Compare the two second derivatives of the last tie at t_L."""
from Merger import I,exact,solve,iso,derivative,slope,half,root

if __name__=='__main__':
    t=I(exact('.260186925507777594496505').l,exact('.260186925507777594496506').r)
    R=solve(lambda R:iso(R,t),lambda R:iso(R,t,True)[0],'.553','.5665')
    gr,gs,X,u,Z,Y,j,jR,p=iso(R,t,True)
    gh=slope(R,t,X,u,Y,p)
    s,q=1-t,half-t
    V=X+R*u
    uR=-jR/(4*u)
    c=Y/X
    XR=-(R+X*(u+R*uR))/V
    YR=XR*c+X*jR/(4*c)
    Yh=-X*(u+R*c*c/V)/2
    x=Y/2
    d=q-x
    D=s*s-d
    A=2*q-d
    xd=root(A/D)*(1-d*t*t/(2*A*D))
    U=root(d-x*x)
    fd=(1-2*x*xd)/(2*U)+x*xd*(1/root(q*q-x*x)-4/root(s*s-4*x*x))
    xR=xd*(1+R/p)/fd
    K=2*(1+R/p)*(2*xR-YR+Yh*gr/gh)
    C=derivative(t,True)
    shift=K*C*C*C/derivative(t)
    for b in [gh,YR,Yh,-gr/gh,xR,fd,K,C,shift]: print(b.bounds(15))
    assert exact('203').r<K.l<=K.r<exact('204').l
    assert exact('.54697824464496').r<shift.l<=shift.r<exact('.54697824464497').l
