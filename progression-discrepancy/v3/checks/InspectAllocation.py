"""Check the variance and each signed term in each class, including outside the groups."""
from fractions import Fraction as F
from collections import defaultdict
from math import gcd
from ast import literal_eval
from pathlib import Path
src=Path(__file__).resolve().with_name('TightForward.cpp').read_text()
def read_table(label,scale):
    t=literal_eval(src.split(label+'[][3]=',1)[1].split(';',1)[0].replace('{','[').replace('}',']'))
    return {(a,b):F(v,scale) for a,b,v in t}
c1=read_table('c1',10**5)
c3=read_table('c3',10**5)
c=read_table('coeff',10**4)
def W(t):return F({1:1331,2:758,3:1054,4:958,6:569,12:567}[gcd(t,12)],1000)
def spectral(t):
    g=gcd(t,12)
    def tagged(v,k=1):return {(1,i,j):k*d for (i,j),d in v.items()}
    out={(0,0,0):W(t)}
    if g==1:out.update(tagged(c1));out[2,9,9]=F('.00136')
    if g==2:out.update(tagged(c,W(2)*F('.021')));out[1,9,9]=F('.02567')
    if g==3:out.update(tagged(c3))
    if g==6:out.update(tagged(c,W(6)*F('.017')))
    return out
odd=[1,3,9,27,81]
nodes={x*2**j for x in odd for j in range(7)}
goal=lambda t:W(t)/t
rows=[]
A=(F('0.6'),F('0.12'),F('1.347424'))
B=(F('0.5'),F('0.1'),F('1.254273'))
rho=F(9,5)
kappa=F('.189')
m={1:F('.28'),3:F('.033'),9:F('.037'),27:F('.038'),81:F(0)}
sums={t:defaultdict(F) for t in nodes}
def plain(t,z):sums[t][0,0,0]+=z
def corr(t,List,z,e=1):
    for (i,j),v in List.items():sums[t][e,i,j]+=v*z
def fork(t,y,lam,r,M):
    plain(4*t,y);plain(2*t,y*lam);plain(t,y*r)
    assert y>0
    rows.append((y,M))
def residual(t):return goal(t)-sums[t][0,0,0]
for x in odd:
    for d in (16,8,4):fork(d*x,residual(4*d*x),*A)
    if x==1:
        # root y as a free parameter, then solve backwards from leaves
        y1=F(528440587651523,2797347960000000)
        a=(residual(4)-y1-B[0]*residual(8))/(A[0]-B[0])
        fork(2,a,*A)
    y2=residual(8*x)
    fork(2*x,y2,*B)
    rate=goal(2*x)*F('.021' if x==1 else '.017')/(y2*B[1])
    assert 0<rate<1
    corr(2*x,c,y2*B[1]*rate)
    y=residual(4*x)
    lam=residual(2*x)/y
    if x==1:
        assert y==y1
        r=(W(1)-m[1])/y
        fork(1,y,lam,r,F('7.705316'))
        e=F('.00136')/(y*r)
        v=F('.02567')/(2*y*lam)
        corr(1,c1,y*r/W(1))
        corr(1,{(9,9):e},y*r,2)
        corr(2,{(9,9):v},y*lam)
        assert F('.01399')-4*e*W(1)>W(1)/200
        assert 1-4*v>F(1,200)
        continue
    assert lam==F(22334183,8952363)
    assert sum(c3.values())/(x*y*rho)==F(2108000,8952363)
    assert x*y*rho>=F('.089')
    fork(x,y,lam,rho,F('4.386301'))
    corr(x,c3,y*rho/(x*y*rho))
    a=x//3
    f=residual(x)-m[x]/x
    w=9*m[a]/(a*f)
    assert f>0 and w>=1
    plain(x,f);plain(a,f*w/9)
    if a==1:corr(a,c1,f*w/(9*W(1)))
    penalty=2*y*rho*kappa/f
    assert 3*F(4,3)*penalty*f==16*y*rho*kappa/2
    b=F('.577351')
    shift=F(2,3)*b*(1-b)+penalty*(1-b)
    A3=w+F(1,3)
    centre=(A3*b*b-shift)/(2*A3*b)
    M=F(4,3)*(F(2,3)+A3*centre**2)
    rows.append((f,M))
for t in nodes:
    assert {k:t*v for k,v in sums[t].items()}==spectral(t)
for t in range(1,128*243*4):
    if t%128==0 or t%243==0:
        inputs=spectral(t)
        assert sum(inputs.values())<=2*W(t)
        assert gcd(t,12) in (3,4,6,12)
    else:
        x=t
        for p in (2,3):
            while x%p==0:x//=p
        assert t//x in nodes and spectral(t)==spectral(t//x)
assert len(rows)==30
L=1-sum(map(goal,nodes))/3
U=L+sum(y*M for y,M in rows)/3
weighted=U+F('.000001')*(L+sum(y for y,M in rows)/3)
assert weighted<F('.878828')
print(len(nodes),'indices,',len(rows),'rows,',sum(len(v) for v in sums.values()),'nonzero identities')
print('L',L,'before errors',float(U),'with 1e-6 each',float(weighted))
print('final conservative gap',float(F('.99999')*F('6.848')*F(29999,30000)/(2*F('9.87'))-F('1.2565')**2*F('.878828')/4))
