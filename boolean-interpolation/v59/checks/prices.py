"""Two stages of line tests and the improvement over edition 23. Python 3, standard library."""
from fractions import Fraction
from math import isqrt
if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

# Fixed integers are scaled by 10^100. Round each operation outwards.
P = 10**100
class Box:
    def __init__(self,x,y=None):
        if y is not None:
            self.a,self.b=x,y
        elif isinstance(x,Box):
            self.a,self.b=x.a,x.b
        else:
            v=Fraction(x)*P
            self.a,self.b=v//1,-(-v//1)
        assert self.a<=self.b
    def __neg__(self): return Box(-self.b,-self.a)
    def __add__(self,z):
        z=Box(z)
        return Box(self.a+z.a,self.b+z.b)
    __radd__=__add__
    def __sub__(self,z): return self+(-Box(z))
    def __rsub__(self,z): return (-self)+z
    def __mul__(self,z):
        z=Box(z)
        prods=[a*b for a in (self.a,self.b) for b in (z.a,z.b)]
        return Box(min(prods)//P,-(-max(prods)//P))
    __rmul__=__mul__
    def __truediv__(self,z):
        z=Box(z)
        assert z.a>0
        return self*Box(P*P//z.b, -(-P*P//z.a))
    def __rtruediv__(self,z): return Box(z)/self
    def __lt__(self,z): return self.b<Box(z).a
    def __gt__(self,z): return Box(z).b<self.a
    def fmt(self,n=42):
        base=10**n
        def show(u):
            whole,rem=divmod(abs(u),base)
            return ('-' if u<0 else '')+str(whole)+'.'+str(rem).zfill(n)
        return '['+show(self.a*base//P)+', '+show(-(-self.b*base//P))+']'

def atan(q):
    x = sum(Fraction((-1)**i,(2*i+1)*q**(2*i+1)) for i in range(82))
    return Box(Box(x).a,Box(x+Fraction(1,165*q**165)).b)

pi = 16*atan(5)-4*atan(239)
root = Box(isqrt(2*pi.a*P), isqrt(2*pi.b*P)+1)
def tail(x):
    # Integral of exp(-x^2/2) with consecutive truncations.
    x=Box(x)
    assert x.a>=0 and x.b<=8*P
    arg=-(x*x/2)
    a=b=x
    for i in range(1,261):
        a=a*arg/i
        b=b+a/(2*i+1)
    # Terms starting at 260 decrease. The last positive term bounds the error.
    return Box('.5')-Box((b-a/521).a,b.b)/root

def log(x):
    x=Box(x)
    assert x.a>=P and x.b<=2*P
    a=(x-1)/(x+1)
    y=a*a
    v=Box(0)
    for i in range(130):
        v+=a/(2*i+1)
        a*=y
    return 2*Box(v.a,(v+a/(261*(1-y))).b)

ln2=log(2)
def lg(x): return log(x)/ln2
def root_down(fun,a,b,n=141):
    a,b=Box(a).a,Box(b).b
    point=lambda u: Box(u,u)
    assert fun(point(a))>0>fun(point(b))
    for _ in range(n):
        m=(a+b)//2
        w=fun(point(m))
        if w>0: a=m
        elif w<0: b=m
        else: raise ArithmeticError('unresolved root sign')
    return Box(a,b)

def inv(x): return root_down(lambda y: tail(y)-x,0,8,82)
def G(h,x):
    y=h-inv(x)
    return 1-tail(y) if y>0 else tail(-y)
def D(x): return lg((1-x)/(3*x))
def Z(x): return lg(4*(1-x)/3)

R=tail(4)
p=root_down(lambda x: Z(x)-2*R-x*D(x),'.24','.24999',184)
k,z,Dstar=p*D(p),Z(p),D(p)
h,A,t,mu,lam=map(Box,('.17255',224,'2.489323e-15','.000003','1.16034e-12'))
s,tau,u=tail(4-h),tail('3.997'),tail('1.5')
Q=k/(s-R)
L0=k/(u-R)
beta=L0/(A+L0)

Jtau=Q*(tail(Box('3.997')-h)-tau)
J98=Q*(Box('.02')-tail(inv(Box('.02'))+h))
assert 0<t<R<tau<s<u
assert Q<Box('233.06327') and Q>233 and Jtau>z and Jtau>k+A*(tau-R) and J98>z
print('p',p.fmt(49))
print('Q',Q.fmt())
print('short chord slack',(Jtau-k-A*(tau-R)).fmt())
print('J(tau) minus z',(Jtau-z).fmt())
print('J(.98) minus z',(J98-z).fmt())
def W(x): return k-(1-beta)*L0*(u-tail(Box('5.5')-inv(x)))
for x,cap in [(2*R,'.0056'),(Box('.0025'),'.00042'),(Box('.06'),'5e-6'),(Box('.205'),'4.9e-7')]:
    w=W(x)
    assert 0<w<cap
    print('W at twice',x.fmt(9),w.fmt(24))

slope=(Box('5e-6')-Box('4.9e-7'))/Box('.29')
v12=Box('.02')*(lg(4/Box('3.354'))-Box('.12'))
v41=Box('.003')*(lg(4/(3+Box(1)/1024))-Box('.41'))
assert Dstar>Box('.02')*Box('1.5') and Box('.354')*Box('.354')>Box(1)/8
assert Dstar>10*Box('.003') and v41>Box('.0000137')
assert z-4*R>Box('.0056')+mu and z-Box('.005')>Box('.00042')+mu
assert v12>Box('.00042')+mu and v12>Box('5e-6')+slope*Box('.12')+mu
assert Box('.17')*mu>Box('4.9e-7')
eps=Box('2e-10')
low=Box('.12')
r=Box('.0003')
extra=Box('4e-14')
assert 0<t<t+extra<eps<tau
assert r<1 and r/2<z and r>lam and Dstar>100*r
assert Box(1)/(2**100*ln2)<Box('1e-12')
assert slope+mu*Box('.75')<r-lam
assert v12>mu+lam and v41>lam
assert Box('.003')>r and Box('.01')>eps
assert 10*Box('1.17')+Box('.5')<13
def U(x):
    return G(h,x)
def dual(x):
    return G(8-2*h,x)
def V_lower(x):
    # Use a uniform lower bound at both chord endpoints.
    assert (U(x)-Box('.1'))/2>Box('.01')
    return dual(Box('.01'))
tmax=t+extra
base,raised,paired=map(dual,(t,tmax,eps/2))
assert dual(eps)-raised>Box('.2')
assert raised-base>Box('3e12')*extra
assert (U(low)-Box('.1'))/2>Box('.01')
assert (U(Box('.49'))-Box('.1'))/2>Box('.2')
# The derivative of U is exp(-h*Phi^{-1}(x)-h^2/2).
assert tail(Box('.1'))<Box('.49') and h*Box('.1')<ln2
assert Box('.5')-Box('1e-12')-Box('1e-6')>Box('.49')
assert Box('1e-6')*Box('1e-6')>extra*5
for name,b,first,target in [
        ('Y',low,paired,Box('1.17')-Box('.75')*Box('.29')),
        ('Y',Box('.41'),paired,Box('1.17')),
        ('P',low,base,1-Box('.75')*Box('.29')),
        ('P',Box('.41'),raised,Box(1))]:
    margin=(U(b)+V_lower(b)+first)/2-target
    print('dimension slack',name,b.fmt(3),margin.fmt(33))
    assert margin>0
excess=1-tail(h)+dual(Box('.2'))+base-2
assert excess>Box('6e-9') and Box(1)/Box('6e11')<Box('2e-12')
print('small entropy margin before losses',excess.fmt(35))
price=Q+lam+lam*R*Q/k
M=Box('233.06327')+13*mu
assert price<Box('233.06327') and M<234 and Box('5e8')*mu>M
slack=lam*(Box('.5')-Box('1e-12'))-M*t
assert slack>Box('1e-19')>lam*lam/1600
assert 232-M/10>200
print('adjusted price',price.fmt(32))
print('payment slack before square bound',slack.fmt(39))
origin=31*p/32
loss=lam*R/(32*Dstar)
oldloss=Box('1.67e-12')*R/(32*Dstar)
old=origin-oldloss
new=origin-loss
upper=p*(1-1/(32*(1-Box('3.03007251617896e-17'))))
for key,num in [('lower expression',new),('gain over edition 23',new-old),
        ('loss from 31p/32',loss),('gap using Theorem 56',upper-new),
        ('equivalent availability',loss/(loss+p/32))]:
    print(key,num.fmt(46))
assert new>Box('.23826376374314652415')
assert new-old>Box('1.6097e-17') and upper-new<Box('3.642e-17')
print('All rational comparisons passed.')
