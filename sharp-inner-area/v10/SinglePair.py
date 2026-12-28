"""Interval signs at a one-pair stationary point, 0 < q <= 1/6.
Run beside Boundary.py, without -O.
"""
from Boundary import I, F, f as half, Q, count

def check(l,k,b):
    # a is xi squared. All variables here are dimensionless.
    k2=k*k
    a=l*k2
    B=b*b
    q=k2*B
    if 6*q.l>F or a.l>3*F: return True
    R=half+l*q
    if (3*R*R).l>F: return True
    s=half+q
    P=b*(1+l*q).sqrt()
    if (4*P+4*P*P*a).l>F: return True
    n=1-a*(1-4*P)
    if n.r<0: return True
    g=(1+a).inv()
    T=(2*R).inv()*g
    z=n*T
    W=2*(1-P*(1-a))*T
    N=((s+R)*(1-l)*q*a+s*s).sqrt()
    f=(1-l)*(1+q*(1-l)*a*(N+s).inv()).inv()
    Z=z*(1+2*P*a)
    V=f*Z
    # J = (1-V)/l without division by l.
    J=(1+q*f*f*k2*(2*R+q*(1-l+f)).inv()
       +f*(2*q+k2*(2*R+1+2*P*a*(1-4*P)-6*P))*T)
    X0=W+z
    Y0=a*W-z
    U0=4*R*f*g
    U=U0*k2
    d=Q+q*(1-V)
    M2=J*(1+V+4*q)*d.inv()
    C2=M2-l*U*U
    if C2.r<0: return True
    C=C2.sqrt()
    D=P+k*B*(C-k*f*X0)
    # Orthogonality of the chord and its midpoint radius.
    eq=C*(P+D-q*f*X0)-k*U0*(1+q*(l*U-2*V))
    if eq.l>0 or eq.r<0: return True
    # Both absent distances must have strict slack.
    coeff=2*f*(1+2*P*a)*(2*d-q*V).inv()
    Dx=coeff*(q*k*f*X0-half*q*C-k*P)
    Dy=coeff*(half+half*q*(f*Y0-V))
    E=k*f*X0-C+z*Dx+k*W*(Dy-f*(1+2*P*a))
    if E.r>=0: return False
    L=M2-4*f*f*k2-4*f*k*z*(z*Dx+W*k*Dy)
    if L.l<=0: return False
    # Test the rotation slope and then the h slope.
    M=C*(half+q*V)-k*D*(l*U+half*V*(2*d+q*V)*(d*d).inv())
    def deriv(dx,dy):
        dv=(q*f*X0-P)*dx+(q*f*Y0+half)*dy
        return D*(C*dx+l*U*k*dy)+dv*M
    if deriv(R*z-q*f*Y0,q*f*X0+R*W).l<=0: return False
    m=R*(2*N).inv()
    return deriv(3*half*Y0-a*m*X0,-3*half*X0-m*Y0).r<0

if __name__=='__main__':
    print('One present pair',count(check,[I(0,F),I(0,4*F),I(0,F//4)],(4,1,16)))
