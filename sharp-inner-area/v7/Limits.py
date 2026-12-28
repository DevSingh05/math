"""Integer interval checks for the one-unit root variation.
Run beside Boundary.py, without -O.
"""
from Boundary import I, F, J, f, Q, sq, count


class D:
    """Value and first derivative."""
    def __init__(self, x, y=0):
        self.x = I(F*x,F*x) if isinstance(x,int) else x
        self.y = I(F*y,F*y) if isinstance(y,int) else y
    def __add__(a, b):
        if isinstance(b, D):
            return D(a.x+b.x,a.y+b.y)
        return D(a.x+b,a.y)
    __radd__=__add__
    def __neg__(a):
        return D(-a.x,-a.y)
    def __sub__(a, b):
        return a+(-b)
    def __rsub__(a, b):
        return (-a)+b
    def __mul__(a, b):
        if isinstance(b, D):
            return D(a.x*b.x,a.x*b.y+a.y*b.x)
        return D(a.x*b,a.y*b)
    __rmul__=__mul__
    def inv(a):
        u = a.x.inv()
        return D(u,-a.y*sq(u))
    def sqrt(a):
        u = a.x.sqrt()
        return D(u,a.y*(2*u).inv())


def test(R,s,g):
    p = (sq(R)-Q).sqrt()
    j = p*R.inv()
    a = ((1-j)*f).sqrt()
    c = ((1+j)*f).sqrt()
    H = c*(1-2*j)*g
    P = (1-sq(H)).sqrt()
    b = a*P+c*H
    C = c*P-a*H
    z = 2*H*P
    w = 1-2*sq(H)
    X = (sq(s)-sq(R*C)).sqrt()-R*b
    x = X*(b*w+C*z)
    y = X*(C*w-b*z)
    T = X*(b*f+p*C)
    v = -2*z*T
    l = (sq(s)-sq(v-f)).sqrt()
    u = p-l
    d = s-Q+v
    k = 4*T*(2*d+v).inv()
    dx = k*((x+u)*f-p)
    dy = k*((y+v)*f+f)
    E = u+z*dx+w*(dy-2*T)
    L = sq(x-u)+sq(y-v)-4*sq(X*C)-4*X*C*z*(dx*z+dy*w)
    xp = R*z-y
    yp = x+R*w
    vp = (x-p)*xp+(y+f)*yp
    up = (v-f)*vp*l.inv()
    der = 2*((x-u)*(xp-up)+(y-v)*(yp-vp))+vp*(1-sq((s-Q)*d.inv()))
    return E,L,der


def slack(R,s,g):
    E,L,_ = test(D(R,1),D(s),g)
    return E.x.r < 0 and L.y.r < 0


def slope(t,b,g):
    t = D(t,1)
    s = 1-t
    N = 3*((s+f)*J+(s-Q).sqrt())
    R = -(sq(t)*b*N.inv())+J
    _,_,der = test(R,s,g)
    return der.x.l > 0 or (t.x.l == 0 and der.y.l > 0)


if __name__=='__main__':
    print('Strict slack',count(slack,[I(56*F//100,J.r),I(75*F//100,F),I(0,F)],(55,4,1)),flush=True)
    print('Slope',count(slope,[I(0,F//4),I(0,F),I(0,F)],(4,1,1)),flush=True)
