"""From the fourth opening to every later depth.
Run with the earlier certificates, python-flint 0.9.0, assertions on.
"""
import Masses as m
import AlignedSix as six
from CapLast import A, J, ctx, pi, test, cut, I
ctx.prec = 128
ctx.cap = 3
t4=I('.496471981302756540772351','.496471981302756540772352')
R4=I('.501727096442198723785905','.501727096442198723785906')
e4=((A('.5')-t4)/(1-t4)).sqrt()
y4=(1-t4-R4)/(1-2*t4)
x4=e4**2
tau4=2*(e4*((1-2*y4)/(2-4*x4*y4)).sqrt()).asin()
L0=A('3.65')
C0=A('2.02')

def calc(e,rad=None):
    z,y,v,w=six.at(e,1,rad)
    p=J([z[0],v[0,0],w[0,0]])
    E=J([e,1])
    y0,P=six.full(E,p)
    f=(1-C0*x4)/(1-C0*E*E)
    return P-L0*f*(y0-A('.5'))
def verify(e):
    j=calc(e)
    if j[1]<0:return 'direct'
    c=calc(e.mid(),[A('1e-20')]*2)
    return 'mean' if c[1]+2*j[2]*(e-e.mid())<0 else 1

def high(U,V,y):
    D=A('1.11')
    L=A('1.22')
    r=A('.749')
    c=y*D.cos()+D.sin()*(1+(y*L.cos()-r)/L.sin())
    bound=pi-D-L+(y+c)*(D/2).tan()+(y+r)*(L/2).tan()+2*y*(U+V).tan()
    bound+=(1+y-c)*(D/2-U).tan()+(1+y-r)*(L/2-V).tan()
    assert bound < A('2.7549')+L0*(y-y4)

def old():
    m.goal=A('1.85')
    assert (A('2.755')-m.goal)/y4 < L0
    for f in [m.check2,m.checkM,m.checkS]:
        args=[I(tau4.lower(),'.16')]
        if f!=m.checkM:
            args.append(I(0,'.22' if f==m.check2 else '.30'))
        print(f.__name__,test(lambda *z: f(e4,y4,*z),args,[1]*len(args)))
    for U in [A('.080'),A('.083')]:
        for V in [U,(pi/2-U-A('.5'))/2]:
            for y in [y4,A('.267')]:
                high(U,V,y)



from CapTransfer import fields, Angles, shifts, cap, offset, upper, full

def enough(e,y,tau,z,w,p=upper):
    t=cap(e,full(e,pi/3)[0])
    k=1-2*e*e*y
    r=1-2*e*e*full(e,pi/3)[0]
    assert 0<t<tau
    capK=tau.cos()*(k+r)/(k*tau.sin()+r*t.sin())
    z=z.max(A(0))
    if not z < A('.10'):return False
    factor=1+capK*(z.sin()+((tau-t)/2).tan())
    return 0<A('2.755')-w and factor*(A('2.755')-w)<L0*y

def two(e, y, q):
    tau = cap(e, y)
    # Through the merger, using the width loss of the repaired test.
    F, _, _, _, T, chi, _, _, _, aa, bb, f, h = fields(e, y, tau, q)
    if F > 0:
        return "out"
    d = aa[6].max(bb[6]).max(A(0))
    r = chi.cos() / ((f + h) / 2).cos()
    weight = (
        pi
        - 2 * chi
        - aa[2]
        - bb[2]
        + (aa[5] / 2).tan()
        + (bb[5] / 2).tan()
        + 2 * chi.tan()
    )
    loss = 2 * d * (1 - r + 2 * r * T**2)
    a = offset(e * e, aa[2], aa[4], aa[0], f)
    b = offset(e * e, bb[2], bb[4], bb[0], h)
    if enough(e, y, tau, a.max(b), weight - loss):
        return "ok"
    return 1


def rotation(e, y, tau, z, v, p=upper):
    # An unshifted single-direction test suffices through tilt .5.
    a = v.delta + v.gamma
    if not (0 < v.L < pi / 2 and 0 < a < A(".5") and 0 < v.gamma < A(".1")):
        return 2
    if not (2 * v.L + a < pi):
        return 3
    if not (v.j > A(".01875") and v.M + 2 * v.j.atan() - v.f > A(".5")):
        return 4
    base = v.M - v.J + ((v.J - v.C) / 2).tan() + v.d + v.j
    w = base - v.gamma**3 / 3 - a * v.gamma**2 / 2
    if enough(e, y, tau, z, w, p):
        return "ok"
    return 5


def stationary(e, y, q):
    # From merger to stationary tilt and, at F=0, the rotation
    # and single-direction tests for the remaining tilts.
    v = Angles(e, y, q)
    z = v.z
    if z.F < 0 or z.s < 0 or v.delta < 0:
        return "out"
    if not v.delta > 0:
        return 6
    b = offset(z.x, z.c, z.d, z.b, z.f)
    a = offset(z.x, z.l, z.h, z.a, 2 * z.i - b)
    if z.F.contains(0):
        check = rotation(e, y, z.tau, a.max(b), v)
        if check != "ok":
            return check
    T, z1, z2, j, L = shifts(z)
    defect = z1.max(z2).max(A(0))
    base = v.M - v.J + ((v.J - v.C) / 2).tan() + v.d + j
    weight = base - 2 * (v.delta + v.gamma) + 2 * T
    w = weight + defect * (4 / (1 + T * T) - 2 - L)
    if enough(e, y, z.tau, a.max(b), w):
        return "ok"
    return 7




if __name__=='__main__':
    if not __debug__:raise RuntimeError("Enable assertions")
    ctx.prec=128
    ctx.cap=3
    assert ctx.prec==128 and len(J([1,1,1]).coeffs())==3
    for e in six.grid(256,0,'.084'):
        assert six.full(e,A('1.15'))[0]>A('.26356')
    p=I('1.185441424728627165458818','1.185441424728627165458819')
    assert A('2.7549')<six.full(e4,p)[1]<A('2.755')
    assert (y4-C0*x4/2)/(1-C0*x4)>A('.2515')
    assert A('.263556')+C0*x4*(A('.5')-A('.263556'))<A('.267')
    assert A('.080')<cap(e4,A('.267'))<tau4<A('.083')
    old()
    for fn,q in [(two,'.22'),(stationary,'.30')]:
        print(fn.__name__,test(lambda u:fn(e4,y4,u),[I(0,q)],[1]))
    assert ctx.cap==3 and ctx.prec==128
    print('slope',test(verify,[I(0,'.084')],[1]),flush=True)
