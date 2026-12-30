"""An independent rational check of the cost and digit-test thresholds.

No additional libraries required. The fork geometry and graph bounds
are external inputs from the sixth edition.
"""
from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("Assertions are required")

def pi_bounds(terms=18):
    # Machin's formula, with alternating series bounds.
    def lo(x):
        return sum((-1)**i*x**(2*i+1)/(2*i+1) for i in range(terms))
    def hi(x):
        return lo(x)+x**(2*terms+1)/(2*terms+1)
    assert terms%2==0
    x,z=F(1,5),F(1,239)
    return 16*lo(x)-4*hi(z),16*hi(x)-4*lo(z)

def coefficient():
    a=F(18013,100000)
    z=F(8952363,80000000)
    c=z*F(9,5)
    k=F(189,1000)
    b=F(577351,10**6)
    cost=a*F(800955825+134471479,3*10**8)+z*F(438630100+124134326,6*10**8)
    for (m,r,scale) in [(2848,335,9),(335,380,27),(380,380,54)]:
        f=F(10540-r,10000)-c
        w=27*F(m,10000)/f
        u=((1+w)*b-F(2,3)-2*c*k*(1-b)/(b*f))/(2*w+F(2,3))
        M=F(4,3)*(F(2,3)+(w+F(1,3))*u*u)
        assert 0<u<b and w>=1
        cost+=M*f/scale
    return cost

pmin,pmax=pi_bounds()
pi2=F(986960441,10**8)
assert 3<pmin<pmax and pmax**2<pi2
C=coefficient()
assert C<F('.876826705')
print('cost',C)
eps=F(1,10**9)
R=F(27393,4000)
assert F('1.0443')**16>2 and F('.684')**16>F(2,3)**15
assert F("1.0443")+F(".684")/15 < F("1.09")
a=F("1.39")/16
assert 1+a+a*a/2>F("1.09")
assert F(2,5)*4*pi2*F('1.001')**2*F('.124')<2
for B,eta,beta,b,A in [
        (F('1.25805'),F(1,10**10),550,540,60_000_000),
        (F('1.2580504'),F(2,10**12),12,11,3_000_000_000)]:
    margin=R*(1-beta*eps)*(1-eps)/(2*pi2)-B**2*F(".876826706")/4
    assert margin>F(9,10**10)
    assert B**2*(F(1,4)+F(6,10**6)) < F(2,5)*(1-eps)
    assert 8*B**2<13*(1-eps)
    # Exponents, in units of log X.
    f=F(1,4)+eta
    y=F(3,4)-5*eta/4
    p=F(3,4)-14*eta/4
    d=F(3,4)-28*eta/4
    q=F(3,4)-30*eta/4
    h=9*eta/4
    v=5*eta/4
    assert f+y<1 and f-p/3<h and f+2*p/3<y
    assert h<2*v and d+v-2*p<=-y
    assert d<y and (d+y)/2<p
    assert q<d and v-2*p < min(-2*q,F("-1.49"))
    assert h+f+y-q < F(".26") and f<q/2
    den=h+y-q+eta/4
    assert den==35*eta/4
    assert den+f<F('.251') and 2*F('.374')<q
    assert (F('.122')-F('1.39')*F('.087'))/16>F('.00006')>den
    assert (F(8,3)**24)>A+1 and 2*(1-F(1,3)+F(1,10)-F(1,42))-F(48,A)>F('1.48')
    tail=F('.74')*F('.087')/A
    low=b*eps*F('.74')*F('.0869')*A
    assert tail>den and low>F('2.05')
    print('B',B,'excess',eta,'margin',margin,'density',den,'tail',tail,'lower',low)
