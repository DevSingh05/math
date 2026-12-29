"""Rational intervals for the complementary rank argument at lambda 4.92e-10."""
from fractions import Fraction as F
from math import isqrt
from functools import lru_cache

S=10**65
def ensure(condition, message):
    if not condition:
        raise ArithmeticError(message)

def down(x):
    return F(x*S//1,S)

def up(x):
    return -down(-x)

def show(label,a,b,n=30):
    def fmt(x):
        u,v=divmod(x,10**n)
        return f'{u}.{v:0{n}d}'
    ensure(0<=a<=b,label)
    print(label, '[',fmt(a*10**n//1),',',fmt(-((-b)*10**n//1)),']')

# Machin's identity. End after a negative and then a positive contribution.
def atan(x):
    a=sum(F((-1)**i,(2*i+1)*x**(2*i+1)) for i in range(84))
    return a,a+F(1,169*x**169)

a0,a1=atan(5)
b0,b1=atan(239)
pi0,pi1=16*a0-4*b1,16*a1-4*b0
root0=F(isqrt(2*pi0*S*S//1),S)
root1=up(root0+F(1,S))
ensure(root0**2<2*pi0<2*pi1<root1**2,'square root bracket')

@lru_cache(None)
def tail(x):
    x=F(x)
    ensure(0<x<8,'tail range')
    # Integral of the alternating Maclaurin series for exp(-v*v/2).
    # After 256 terms all subsequent terms strictly decrease in magnitude.
    v=x
    total=0
    for i in range(256):
        total+=v/(2*i+1)
        v*= -x*x/(2*i+2)
    lo=F(1,2)-(total+v/513)/root0
    hi=F(1,2)-total/root1
    ensure(0<lo<hi<F(1,2),'positive normal bounds')
    return down(lo),up(hi)

def log(x):
    z=(x-1)/(x+1)
    ensure(0<z<=F(1,3),'log range')
    value=sum(2*z**(2*i+1)/(2*i+1) for i in range(84))
    return down(value), up(value+2*z**169/(169*(1-z*z)))

l2,h2=log(F(2))
def lg(x):
    a,b=log(x)
    return down(a/h2),up(b/l2)

def parameters(p):
    return lg(4*(1-p)/3),lg((1-p)/(3*p))

p=F('.24594969160582870792365246103504898881')
ph=p+F('1e-38')
R,Rh=tail(4)
(z0,zh),(D0,Dh)=parameters(p)
(z,z1),(D,D1)=parameters(ph)
ensure(z0>2*Rh+p*Dh and z1<2*R+ph*D,'four-symbol entropy root')
k,kh=p*D,ph*Dh
h,A,v,theta,a,mu,lam,t=map(F,('.1','227','1.5','.12','.06','.002','4.92e-10','4.25e-13'))
s,sh=tail(4-h)
tau,tauh=tail('3.997')
u,uh=tail(v)
ensure(0<t<R<Rh<tau<tauh<s<sh<a<u<uh,'rates')
Q,Qh=k/(sh-R),kh/(s-Rh)
jl=Q*(tail('3.897')[0]-tauh)
jh=Qh*(tail('3.897')[1]-tau)
ensure(1<Q<Qh<470 and jl>max(zh,kh+A*(tauh-R)),'short comparison')
show('Q',Q,Qh,16)
show('J(tau) minus short chord',jl-kh-A*(tauh-R),jh-k-A*(tau-Rh),16)
ensure(tail(2)[0]>F('.02')>tail('2.1')[1],'quantile of .98')
ensure(Q*(tail('2.1')[0]-tail('2.2')[1])>zh,'J(.98) endpoint')

def W(name,x,xh,arg0,arg1,cap):
    arg0,arg1=F(arg0),F(arg1)
    ensure(tail(arg0)[0]>xh>=x>tail(arg1)[1],name+' inverse')
    y,yh=tail(4+v-arg0)[0],tail(4+v-arg1)[1]
    ensure(0<y<yh<u,'late sign')
    # W = k - A*k*(u-y)/(k+A*(u-R)).
    lo=k-A*kh*(uh-y)/(k+A*(u-Rh))
    hi=kh-A*k*(u-yh)/(kh+A*(uh-R))
    show(name,lo,hi,16)
    ensure(0<lo<=hi<F(cap),name+' cap')
    return hi

w0=W('W(4R)',2*R,2*Rh,'3.832','3.834','.0056')
w1=W('W(.005)',F('.0025'),F('.0025'),'2.807','2.808','.00042')
w2=W('W(.12)',a,a,'1.5547','1.5548','5e-6')
w3=W('W(.41)',F('.205'),F('.205'),'.82388','.82390','4.32e-7')
ensure(z-4*Rh>w0+mu and z-F('.005')>w1+mu,'D first two chords')
# Dyadic upper estimates on 2^(-D/temperature).
def lowline(temp,b,arg,exponent):
    temp,b,arg=map(F,(temp,b,arg))
    ensure(D>temp*exponent and arg**exponent.denominator>=F(1,2**exponent.numerator),'temperature')
    return temp*(lg(4/(3+arg))[0]-b)

v12=lowline('.02','.12','.354',F(3,2))
v17=lowline('.017','.12','.3',F(7,4))
v39=lowline('.005','.39','.015625',F(6))
v41=lowline('.003','.41','.0009765625',F(10))
ensure(v12>w1+mu and v17>w1+mu,'D right interval')
e0,e1=F('5e-6'),F('4.32e-7')
slope=(e0-e1)/F('.29')
ensure(slope<F('.003')-lam and 0<lam<F('.003'),'prefix transfer slope')
ensure(v12>mu+e0+slope*F('.12'),'low residual')
ensure(v39>mu*F('.01')+e0,'middle residual')
ensure(v41>mu*F('.001')+e0 and v41>lam*(F('.41')-2*R),'high residual')
ensure(mu*F('.000217')>e1,'top residual')
ensure(lg(F(4,3))[1]<F('.42')<F('.98'),'last interval X')
ensure(F('.02')*lg(F(16,13))[1]<F('.006')<z and Dh<F('.04'),'bound intercepts X')
# At the two complementary degrees, average the two dimension bounds.
ensure(tail('7.439')[1]<theta*t,'inverse for first flag')
ensure(2*theta*t<(1-theta)*F('.119') and tail('1.3')[1]<(1-theta)*F('.119'),'inverse for second flag')
G1=1-tail('.361')[1]
G2=1-tail('6.5')[1]
ensure(G1>F('.6407') and G2>F('.99999999'),'individual bounds')
high=((1-theta)*F('.409')+G1+G2)/2
show('average high rank bound', high,high,16)
ensure(high>F('1.000217'),'high rank')
ensure(slope+F('.44')*mu<F('.003')-lam,'linear residual transfer')
ensure((1-theta)==F('.88'),'slope of average grouped contribution')
# Each exceptional site loses at most 1.000217, rounded up to 1.001.
ensure((Qh+1001*mu)*t<lam*(F('.41')-2*Rh),'completion price')
price=(Qh+1001*mu)*t
show('completion slack',lam*(F('.41')-2*Rh)-price,
     lam*(F('.41')-2*R)-(Q+1001*mu)*t,24)
lossh,loss=lam*Rh/(32*D),lam*R/(32*Dh)
lower,upper=31*p/32-lossh,31*ph/32-loss
show('lower expression',lower,upper,36)
show('density loss',loss,lossh,36)
old=F('3.0936893e-7')
show('gain over edition 21',lower-(31*ph-old*R/Dh)/32,upper-(31*p-old*Rh/D)/32,36)
print('All rational comparisons passed.')

ensure(lower>F('.238263763743131020'),'printed bound')
ensure(lossh<F('1.554e-14'),'gap')
ensure(lower-(31*ph-old*R/Dh)/32>F('9.75596941e-12'),'gain')
