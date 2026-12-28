"""Check boundary-triple inequalities by integer intervals. Python >= 3.9."""
from math import isqrt
if not __debug__:
    raise SystemExit("Run with assertions enabled.")

F = 10**18

class I:
    def __init__(self, l, r):
        self.l, self.r = l, r
    def __neg__(self):
        return I(-self.r, -self.l)
    def __add__(self, a):
        if type(a) == int:
            a = I(a * F, a * F)
        return I(self.l + a.l, self.r + a.r)
    __radd__ = __add__
    def __sub__(self, a):
        return self + (-a)
    def __rsub__(self, a):
        return (-self) + a
    def __mul__(self, a):
        if type(a) == int:
            a = I(a * F, a * F)
        z = (self.l*a.l, self.l*a.r, self.r*a.l, self.r*a.r)
        return I(min(z)//F, -(-max(z)//F))
    __rmul__ = __mul__
    def inv(self):
        assert self.l > 0
        return I(F**2//self.r, -(-F**2//self.l))
    def sqrt(self):
        assert self.l > 0
        return I(isqrt(self.l*F), 1+isqrt(self.r*F))

def sq(z):
    return z*z

f = I(F//2, F//2)
Q = f*f
rt = I(3*F, 3*F).sqrt()
J = rt.inv()

def residual(R, s, k, constants=(f,Q,rt,J)):
    f,Q,rt,J = constants
    p = (sq(R)-Q).sqrt()
    j = p*R.inv()
    D = (sq(s)-Q).sqrt()
    L = 3*((s+f)*J+(s-Q).sqrt())*(2*s-f)
    U = rt*D+2*s-f
    A = ((1-j)*f).sqrt()
    C = ((1+j)*f).sqrt()
    H = C*(1-2*j)
    S = k*H
    W = (1-sq(S)).sqrt()
    b = A*W+C*S
    c = C*W-A*S
    z = 2*S*W
    w = 1-2*sq(S)
    r = b*w+c*z
    n = c*w-b*z
    V = (sq(s)-sq(R*c)).sqrt()
    X = V-R*b
    x = X*r
    y = X*n
    v = -2*z*X*(f*b+p*c)
    l = (sq(s)-sq(v-f)).sqrt()
    d = s-Q+v
    ar = -f*(R*p).inv()
    hr = 3*k*ar*(1-sq(H)).sqrt()*W.inv()
    br = (ar+hr)*f
    cr = (ar+3*hr)*f
    Xr = -(R+X*(b+R*c*br))*V.inv()
    xr = Xr*r+X*n*cr
    yr = Xr*n-X*r*cr
    T = 4-2*y+2*(x-p)*(f-v)*l.inv()-sq((s-Q)*d.inv())
    Gr = (2*l+T*(x-p))*(xr-R*p.inv())+(T*(y+f)-2*v-1)*yr
    return Gr+L*(1-U.inv())


class D:
    def __init__(self, x, d=0):
        self.x = I(x*F,x*F) if type(x)==int else x
        self.d = I(d*F,d*F) if type(d)==int else d
    def __neg__(self):
        return D(-self.x,-self.d)
    def __add__(self,a):
        if type(a)==int:
            a = D(a)
        return D(self.x+a.x,self.d+a.d)
    __radd__ = __add__
    def __sub__(self,a):
        return self+(-a)
    def __rsub__(self,a):
        return (-self)+a
    def __mul__(self,a):
        if type(a)==int:
            a = D(a)
        return D(self.x*a.x,self.d*a.x+self.x*a.d)
    __rmul__ = __mul__
    def inv(self):
        r = self.x.inv()
        return D(r,-self.d*r*r)
    def sqrt(self):
        r = self.x.sqrt()
        return D(r,self.d*(2*r).inv())

def derivatives(R,s,k):
    constants = tuple(D(v) for v in (f,Q,rt,J))
    return [residual(D(R,int(i==0)),D(s,int(i==1)),D(k,int(i==2)),constants).d for i in range(3)]

def test(R,s,k):
    if residual(R,s,k).r < 0:
        return True
    if R.r == J.r and s.r == F and k.l == 0:
        a,b,c = derivatives(R,s,k)
        if R.l <= J.l and a.l > 27*F and b.l > F and c.r < -4*F:
            print('Corner derivatives bounded by 27, 1, -4')
            return True
    return False

def count(fn, intervals, weights):
    stack = [intervals]
    leaves = 0
    while stack:
        box = stack.pop()
        try:
            if fn(*box):
                leaves += 1
                continue
        except AssertionError:
            pass
        i = max(range(len(box)),key=lambda k: weights[k]*(box[k].r-box[k].l))
        a,b = box[i].l, box[i].r
        m = (a+b)//2
        assert a < m < b, [(v.l/F,v.r/F) for v in box]
        for L,R in [(a,m),(m,b)]:
            stack.append(box[:i]+[I(L,R)]+box[i+1:])
    return leaves

if __name__=='__main__':
    print('Derivative', count(test,[I(56*F//100,J.r),I(75*F//100,F),I(0,F)],(55,4,1)),flush=True)

def contact(R,s):
    p = (sq(R)-Q).sqrt()
    j = p*R.inv()
    L = 3*((s+f)*J+(s-Q).sqrt())*(2*s-f)
    a = (1-sq(j)).sqrt()
    b = (sq(s)-sq(j)).sqrt()
    var = 3*(J+R)*(4*sq(j)+2*j-1)*sq(s)*(4*sq(R)*(j+f)*L).inv()
    rhs = 2*j*(1-2*sq(j))*sq((1+s)*(a+b).inv())
    return (var+f-rhs).l > 0

if __name__=='__main__':
    print('Two-unit contact',count(contact,[I(56*F//100,J.r),I(75*F//100,F)],(55,4)),flush=True)
