"""List ceiling. Run with python3 -IB listcap.py."""
from functools import lru_cache
from math import isqrt
from fractions import Fraction
if not __debug__:
    raise RuntimeError("Run with assertions.")
S=10**60
def up(a,b):return -((-a)//b)
def atan(x):
    a=sum(Fraction((-1)**j,(2*j+1)*x**(2*j+1)) for j in range(60))
    return a,a+Fraction(1,121*x**121)
a,b=atan(5)
c,d=atan(239)
lo=isqrt((S*S*(8*a-2*d))//1)
hi=isqrt((S*S*(8*b-2*c))//1)+1
assert hi-lo<=2
@lru_cache(None)
def exp(x):
    assert abs(x)<=100*S
    a=abs(x)
    l=h=y=z=S
    for j in range(1,49):
        y=y*a//(256*j*S)
        z=up(z*a,256*j*S)
        l+=y; h+=z
    h+=2*up(z*a,256*49*S)
    for i in range(8):
        l=l*l//S; h=up(h*h,S)
    return (S*S//h,up(S*S,l)) if x<0 else (l,h)
def E(x):return exp(x)[1]
@lru_cache(None)
def gauss(x):
    # Bounds the unnormalized Gaussian mass above x.
    if x<0:
        l,h=gauss(-x)
        return 2*lo-h,2*hi-l
    assert x<=10*S
    l=h=y=z=x
    for j in range(1,241):
        n=x*x*(2*j-1)
        d=2*j*(2*j+1)*S*S
        y=y*n//d; z=up(z*n,d)
        if j%2:l-=z;h-=y
        else:l+=y;h+=z
    l-=up(z*x*x*481,482*483*S*S)
    assert 0<=l<=h and h-l<S//10**30
    return lo-h,hi-l
@lru_cache(None)
def J(q,t=0):
    assert q*q%(2*S)==0
    u,v=gauss(q+t)
    l,h=exp(q*q//(2*S))
    return u*l//S,up(v*h,S)
four=4*S
# Quantile and moment comparisons.
assert gauss(250*S//100)[1]*160<2*lo
assert gauss(190*S//100)[0]*40>2*hi
assert J(25*S//10)[0]*283>100*S
r0=992*S//1000
r1=993*S//1000
assert r0*r0<S*S-(S//8)**2<r1*r1
assert 4*S*(S-r0)<4*r0*S//100
assert up(283*S*S//800-4*S*(S-r1),r1)<33*S//100
assert 120*190*S*S//100000-4*S*(S-r0)>0
assert up(125*S*S//1000*10,19*r0)+S//50<9*S//100
assert 9**3*4000<3*100**3
assert 2*16+76>=100
assert (8*S*S//r0+233*S//100+1)*125<132*r0*10
assert E(-3072*12**2*S//10**6+8*132**2*S//10**6)*4<3*r0
assert (190*120*S//100000)-(4000*(S-r0)//1000)>=196*S//1000
assert 17*E(-368*196*S//100000)<24*368*S//1000
assert exp(-8*S)[0]*S//(2*hi)>S//10**4
assert 2*S//(2**80)<(S//10**19)//10**4
# Wider regime.
assert lo*8>10*S and hi*7<10*S
assert 4*r0+80*S//8<15*r0
assert 15**3<6*1000
assert 17*(4*E(24*S//100)//100+up(100*S,368)+1)<57*S//10
assert (8*S*S//r0+233*S//100+1)*10<105*r0
assert 100*S*S<102*r0*r0 and 51*4+105**2<3072*4

# t controls the cap on the base layers. All d and t are in thousandths.
def cost(t):return J(four,t*S//1000)[1]+S//10**19
def want(d):
    return 10**17*E(-(8000+d)**2*S//2000000)
def certify(wide):
    bottom,charge=(-40,59) if wide else (-20,25)
    def price(d,t):
        return gauss((t-max(-320,d-330))*S//1000)[0]-(2*max(bottom,d)+charge)*S//1000
    discount=exp(-320**2*S//2000000)[0]
    global_w=up(want(320)*S,discount)
    total=up(17*global_w,100)
    weights=[]
    for d in range(320,bottom-1,-2):
        need=want(-320 if d==bottom else d-2)
        got=global_w*discount//S+sum(w*price(d,t)//S for w,t in weights)
        if got>=need:continue
        best=None
        for t in range(40,5001,10):
            g=price(d,t)
            if g<=0:continue
            w=up((need-got)*S,g)
            c=up(w*cost(t),S)
            if best is None or c<best[0]:best=(c,w,t)
        assert best is not None
        c,w,t=best
        assert got+w*price(d,t)//S>=need
        total+=c
        weights.append((w,t))
    pair=-4*(S+r0)*736//100+736**2*S//1280000
    assert 17*160<28*100
    extra=10**17*392*E(pair)
    total=(total if wide else up(3*total,4))+extra
    print("Wide range" if wide else "Narrow range")
    print("Positive prefix weights",len(weights))
    print("Raw-pair allowance in millionths of 10^-17",up(extra*10**6,S))
    print("Ceiling in millionths of 10^-17",up(total*10**6,S))
    assert total<(5816 if wide else 3635)*S//100
def check_example():
    # Verify the parameters of the 249 listed triples without running their proof.
    import ast
    from pathlib import Path
    tree=ast.parse(Path(__file__).with_name("upper39.py").read_text())
    data,=[ast.literal_eval(node.value) for node in tree.body
           if isinstance(node,ast.Assign) and isinstance(node.targets[0],ast.Name)
           and node.targets[0].id=="M"]
    s=Fraction(20200,163841)
    assert Fraction(".12")<=s<=Fraction(".125") and len(data)==249
    mass=0
    for length,n,d in data:
        assert 36800000<=length<=60000000 and n>0 and 3<=d<=10
        p=1-Fraction(434,435)**d
        assert Fraction(1,160)<=p<=Fraction(1,40)
        mass+=n*p*Fraction(435**10,10**45)
    assert mass<Fraction(".159")
    print("249 lists within the narrower range")

if __name__=="__main__":
    check_example()
    certify(False)
    certify(True)
