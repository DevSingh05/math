"""An alternative exact verification of the strip vertices and their common centres."""
from fractions import Fraction as F
from itertools import combinations, product
def solve(*rows):
    M=[[F(x) for x in row] for row in rows]
    for i in range(len(M)):
        piv=next((j for j in range(i,len(M)) if M[j][i]),None)
        if piv is None:
            return
        M[i],M[piv]=M[piv],M[i]
        M[i]=[a/M[i][i] for a in M[i]]
        for j in range(len(M)):
            if i!=j:
                M[j]=[a-b*M[j][i] for a,b in zip(M[j],M[i])]
    return tuple(r[-1] for r in M)
T=F(707107,10**6)
H=F(1,2)
# x in [-a,T-a], y in [-b,T-b], x+y in [d,d+H].
planes=set()
for a in (0,T):
    planes.update([(1,0,0,a),(0,1,0,a)])
for (u,i),(v,j),w in product(((0,0),(0,-1),(T,-1)),((0,0),(0,-1),(T,-1)),(0,H)):
    planes.add((-i,-j,1,u+v-w))
strips=set()
for q in combinations(planes,3):
    xyz=solve(*q)
    if xyz is None: continue
    a,b,d=xyz
    if 0<=a<=T and 0<=b<=T and -H<=d+a+b<=2*T:
        strips.add(xyz)
cells=[]
for a,b,d in strips:
    borders=[(1,0,x) for x in (-a,0,T-a)]+[(0,1,y) for y in (-b,0,T-b)]+[(1,1,z) for z in (d,d+H)]
    S=set()
    for q in combinations(borders,2):
        p=solve(*q)
        if not p: continue
        x,y=p
        if -a<=x<=T-a and -b<=y<=T-b and d<=x+y<=d+H:
            S.add(p)
    assert S
    cells.append(sorted(S))
print('strips, vertex incidences',len(cells),sum(map(len,cells)))
def bound(S,A,B,k):
    low=min(x+y for x,y in S)
    high=max(x+y for x,y in S)
    def score(p):
        x,y=p
        return 1-abs(x)-abs(y)+(x*x+y*y)/2 + k*B*(x+y-low)*(high-x-y)
    def norm2(u,v):
        return A*(u*u+v*v)+B*(u+v)**2
    def cost(p,u,v):
        x,y=p
        return score(p)+norm2(x-u,y-v)
    def centers():
        yield from S
        for p,q in combinations(S,2):
            dx=q[0]-p[0];dy=q[1]-p[1]
            t=(1+(score(q)-score(p))/norm2(dx,dy))/2
            yield p[0]+dx*t,p[1]+dy*t
        def line(p,q):
            c=cost(p,0,0)-cost(q,0,0)
            return c-cost(p,1,0)+cost(q,1,0),c-cost(p,0,1)+cost(q,0,1),c
        for p,q,r in combinations(S,3):
            z=solve(line(p,q),line(p,r))
            if z: yield z
    return min(max(cost(p,x,y) for p in S) for x,y in centers())
for lam,rho,target1,target2 in [(F(3,5),F(3,25),1347424,1339945),(F(13,5),F(41,5),10777513,4316566)]:
    for r,k,t in [(rho,F(3,4),target1),(rho/5,0,target2)]:
        top=max(bound(S,F(1,2)+4*lam,16*r,k) for S in cells)
        assert top<=F(t,10**6)
        print('upper bound',t/1e6,'maximum',float(top),'slack',float(F(t,10**6)-top))
