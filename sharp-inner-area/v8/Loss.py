"""Single crossing at fixed depth. Run with assertions enabled alongside Boundary.py."""
from Boundary import F, I, count, f, Q, sq


def det(a, b):
    return a[0]*b[1]-a[1]*b[0]


def sub(a,b):
    return (a[0]-b[0],a[1]-b[1])


def test(R, s, z, delta=None, bound=0):
    # For the endpoints replace the flag z=0,1 by the half-angle sine.
    p = (sq(R)-Q).sqrt()
    j = p*R.inv()
    a = ((1-j)*f).sqrt()
    C = ((1+j)*f).sqrt()
    if type(z) is int:
        z = C*(1-2*j) if z else I(0,0)
        assert z.r < 60*F//1000
    w = (1-sq(z)).sqrt()
    b, c = a*w+C*z, C*w-a*z
    S, T = 2*z*w, 1-2*sq(z)
    V = (sq(s)-sq(R*c)).sqrt()
    X = V-R*b
    P, Y = R+X*b, X*c
    x0, y0 = X*(b*T+c*S), X*(c*T-b*S)
    if delta is None:
        x, y = x0, y0
        v = -2*S*X*(f*b+p*c)
    else:
        l = S*delta
        m = (1-sq(l)).sqrt()
        # Factor S=sin(h) out of the change in A and the value of v.
        d0 = -l*delta*(1+m).inv()
        dx = d0*(x0+R*T)-delta*(y0-R*S)
        dy = delta*(x0+R*T)+d0*(y0-R*S)
        x, y = x0+S*dx, y0+S*dy
        t = -2*X*(f*b+p*c)+(-R*T-p)*dx+(R*S+f)*dy
        assert t.r < 0
        v = S*t
    r = (sq(s)-sq(v-f)).sqrt()
    d = s-Q+v
    k = 4-2*y+2*(x-p)*(f-v)*r.inv()-sq((s-Q)*d.inv())
    # Gradient of E with respect to x-p and y at fixed s.
    gx, gy = 2*r+k*(x-p), k*(y+f)-2*v-1
    if delta is None:
        Xh = -R*X*c*f*V.inv()
        G = gx*(Xh*(b*T+c*S)+3*f*y)+gy*(Xh*(c*T-b*S)-3*f*x)
        if bound:
            value = sq(x-p+r)+sq(y-v)-4*sq(s-f)+sq(v)*d.inv()
            if bound < 0:
                return value.l > 0
            return (value - I(0,121*F//1000)*G).r < 0
        return max(G.r,-G.l) < 54*F//1000
    gl = (gx*(R*S-y)+gy*(x+R*T))*m.inv()
    assert gl.l > F//4
    # Keep H-h and l fixed, independent of the box coordinate delta.
    ar = -f*(R*p).inv()
    Xr = -(R+X*(b+2*ar*R*c))*V.inv()
    Pr, Yr = 1+Xr*b+2*ar*X*c, Xr*c-2*ar*X*b
    Ur, Vr = m*Pr-l*Yr-1, l*Pr+m*Yr
    xr, yr = T*Ur+S*Vr+3*ar*y, T*Vr-S*Ur-3*ar*x
    gr = gx*(xr-R*p.inv())+gy*yr
    ml = R*(l*m.inv()*P+Y)
    mr = (1-m)*(P+R*Pr)+l*(Y+R*Yr)
    assert ml.l > 0 and (mr-ml*gr*gl.inv()).l > F//20
    u = p-r
    L = ((x+u)*f-p, (y+v)*f+f)
    A, B = (x,y), (u,v)
    assert det(sub(A,B),L).l > 0
    # Factor S out of W, the first slack test and det(N3,N4).
    coeff = -2*t*(2*d+v).inv()
    D, E = coeff*L[0], coeff*L[1]
    X1, X2 = (u+S*D,v+S*E), (x+S*D,y+S*E)
    X3 = X*(b*T-c*S), -X*(c*T+b*S)
    V1, V2, V3 = (-R*T,R*S), (p,f), (p,-f)
    assert ((V1[0]-X1[0])*dx+(V1[1]-X1[1])*dy-2*Y*(X1[0]+T*(t+E))).l > 0
    assert (4*sq(s-f)-sq(2*Y*S+S*(dx+D))-sq(2*Y*T+S*(dy+E))).l > 0
    N = [sub(X3,V1),sub(A,V1),sub(A,X1),sub(X2,B),sub(V2,B),
         sub(V2,X3),sub(X2,V3),sub(X1,V3),sub(V1,X3)]
    for i in range(8):
        if i != 2:
            assert det(N[i], N[i+1]).l > 0
    for n in N[1:-1]:
        assert det(N[0], n).l > 0
    return True


if __name__ == '__main__':
    B = [I(5650*F//10000,5695*F//10000), I(75*F//100,771*F//1000)]
    for sign, radius in [(-1, B[0].l), (1, B[0].r)]:
        print('localization',sign,count(lambda s: test(I(radius,radius),s,1,bound=sign), [B[1]], (1,)),flush=True)
    for h in [0,1]:
        print('endpoint',h,count(lambda R,s:test(R,s,h), B, (5,1)),flush=True)
    print('family', count(test,B+[I(0,60*F//1000),I(-22*F//100,22*F//100)], (1000,120,80,3)),flush=True)
