"""Second proof check by affine elimination in translated strip coordinates."""
from fractions import Fraction as F
from itertools import product, combinations
from math import gcd
from collections import defaultdict
if not __debug__: raise RuntimeError("Assertions required")
T, H, T3 = F(707107,10**6), F(1,2), F(577351,10**6)
assert 2*T*T>1 and 3*T3*T3>1
C = F(7461,10**4)
params={
    'A':(F(3,5),F(3,25),1347424),
    'B':(F(1,2),F(1,10),1254273),
    'C':(F(5,2),F(4,5),3487276),
    'D':(F(5,2),F(1),3656195),
    'E':(F(13,5),F(41,5),10777513)}
def W(t): return F({1:1367,2:762,3:1070,4:915,6:520,12:518}[gcd(t,12)],1000)
assert sum(map(W,range(12)))==12
def solve(rows):
    a=[list(map(F,row)) for row in rows]
    n=len(a)
    for i in range(n):
        j=next((k for k in range(i,n) if a[k][i]),None)
        if j==None:return
        a[j],a[i]=a[i],a[j]
        a[i]=[x/a[i][i] for x in a[i]]
        for j in range(i+1,n):
            a[j]=[x-y*a[j][i] for x,y in zip(a[j],a[i])]
    x=[0]*n
    for i in reversed(range(n)):
        x[i]=a[i][-1]-sum(a[i][j]*x[j] for j in range(i+1,n))
    return tuple(x)
nodes=[2**i*3**j for j in range(5) for i in range(7)]
rows={}
bounds={}
for t in nodes:
    keys={1:'AEF',2:'AB',3:'ACG',9:'ADG',27:'ADG',81:'AD',6:'B',18:'B',54:'B',162:'B'}
    for k in keys.get(t,'A' if 4*t in nodes else ''):
        if k in params:
            lam,rho,z=params[k]
            rows[t,k]={t:rho,2*t:lam,4*t:1}
            bounds[t,k]=F(z,10**6)
        else:
            w={'F':F(63,8),'G':F(1)}[k]
            rows[t,k]={t:w/9,3*t:1}
            a=w+F(1,3)
            v=((1+w)*T3-F(2,3))/(2*a)
            M=F(2,3)+a*v*v
            assert M==F(2,3)-F(2,3)*T3*(1-T3)+a*(T3-v)**2
            bounds[t,k]=4*M/3
assert len(rows)==35
y=dict(zip(rows,solve([[r.get(t,0) for r in rows.values()]+[W(t)/t] for t in nodes])))
assert min(y.values())>0
coeff=defaultdict(F)
clocks={}
for (t,k),row in rows.items():
    for n,u in row.items():
        mass=u*y[t,k]
        f=0
        g=0
        if n==1:
            g=(F(2,1000)*W(1)/mass if k=='E' else 0)
            f=1-g
        elif (t,k,n)==(1,'E',2):f=F(46,1000)*W(2)/(2*mass)
        elif n==t and k in 'CD':f=F(55,1000)*W(n)/(n*mass)
        assert min(f,g)>=0 and f+g<=1
        coeff[n,'raw']+=mass
        coeff[n,'first']+=f*mass
        coeff[n,'second']+=g*mass
        clocks[t,k,n]=f,g
for n in nodes:
    d=W(n)/n
    assert coeff[n,'raw']==d
    assert coeff[n,'first']==d*F({1:998,2:46,3:55}.get(gcd(n,12),0),1000)
    assert coeff[n,'second']==d*F(2 if gcd(n,12)==1 else 0,1000)
print('row multipliers and clock allocations passed',len(nodes),'steps, min',min(y.values()))
# Independently count the complementary singleton weights over their exact period.
period=128*243
rem=sum(W(t) for t in range(period) if t%128==0 or t%243==0)/period
assert rem==1-sum(W(n)/n for n in nodes)/3
assert rem+sum(y.values())/3<=1
cost=rem+sum(y[r]*bounds[r] for r in rows)/3
test=F(88297,100000)
B=F(783,625)
assert cost+F(1,10**6)<test
assert 8*B*B*100000<13*99999
margin=F(99999,100000)*F(6842,1000)*F(2999,3000)/(2*F(987,100))-B**2*test/4
assert margin>F(29,10**6)
print('singleton weight',rem,'upper',cost,float(cost),'gap',margin,float(margin))

# Parameters a,b,h define the translated domain -a<=x<=T-a, -b<=y<=T-b, h<=x+y<=h+H.
planes={(1,0,0,0),(1,0,0,T),(0,1,0,0),(0,1,0,T)}
for (x0,l),(y0,r),z in product(((0,0),(0,1),(T,1)),((0,0),(0,1),(T,1)),(0,H)):
    planes.add((l,r,1,x0+y0-z))
pverts=set()
for sys in combinations(planes,3):
    xyz=solve(sys)
    if not xyz:continue
    a,b,h=xyz
    if 0<=a<=T and 0<=b<=T and -H<=h+a+b<=2*T:pverts.add(xyz)
def vertices(a,b,h):
    border=[(1,0,x) for x in (-a,0,T-a)]+[(0,1,y) for y in (-b,0,T-b)]+[(1,1,s) for s in (h,h+H)]
    points=set()
    for lines in combinations(border,2):
        v=solve(lines)
        if not v:continue
        x,y=v
        if -a<=x<=T-a and -b<=y<=T-b and h<=x+y<=h+H:points.add(v)
    return sorted(points)
cells=[(h,vertices(a,b,h)) for a,b,h in sorted(pverts)]
assert len(cells)==50 and sum(len(p) for h,p in cells)==186 and sum(len(p)**3 for h,p in cells)==4242
def check(k,t):
    lam,rho,z=params[k]
    A=4*lam+F(1,2)
    D=16*rho
    M=F(z,10**6)
    f,g=clocks[t,k,t]
    r=clocks[t,k,2*t][0]
    def norm(x,y):
        return A*(x*x+y*y)+D*(x+y)**2
    def score(p,u,v):
        x,y=p
        return 1-abs(x)-abs(y)+(x*x+y*y)/2+norm(x-u,y-v)+C*f*D*(x+y-h)*(h+H-x-y)
    def line(p,q):
        def diff(u,v):return score(p,u,v)-score(q,u,v)
        return diff(0,0)-diff(1,0),diff(0,0)-diff(0,1),diff(0,0)
    def centers(P):
        yield from P
        for p,q in combinations(P,2):
            a,b,c=line(p,q)
            x,y=p
            dx,dy=q[0]-x,q[1]-y
            ratio=(c-a*x-b*y)/(a*dx+b*dy)
            yield x+dx*ratio,y+dy*ratio
        for p,q,z in combinations(P,3):
            uv=solve([line(p,q),line(p,z)])
            if uv:yield uv
    def detour(p,q,z):
        a,b=q[0]-p[0],q[1]-p[1]
        c,d=z[0]-q[0],z[1]-q[1]
        return C*(g*D*(a+b)*(c+d)+4*r*lam*(a*c+b*d))
    least=M
    for h,P in cells:
        found=False
        for u,v in centers(P):
            L={p:M-score(p,u,v) for p in P}
            if min(L.values())<0:continue
            slack=min(L.values())
            if g or r:slack=min((L[p]+2*L[q]+L[z])/4-detour(p,q,z) for p,q,z in product(P,repeat=3))
            if slack>=0:
                least=min(least,slack)
                found=True
                break
        assert found,(t,k,h,P)
    print('step',t,'row',k,'first',float(f),'second',float(g),'middle',float(r),'minimum slack',float(least))
for k,t in [('A',1),('A',2),('B',2),('E',1),('C',3),('D',9),('D',27),('D',81)]:check(k,t)
