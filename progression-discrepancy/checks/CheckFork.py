"""Check the seven path variance inequality, the 35 weights and the final margin.
Run with Python 3 and assertions enabled. No third-party packages required.
"""
from fractions import Fraction as F
from itertools import combinations,product

T,H=F(707107,1000000),F(1,2)
# lambda, rho, upper bound
fork={
 'A':(F(3,5), F(3,25), F(1347424,1000000)),
 'B':(F(1,2), F(1,10), F(1254273,1000000)),
 'C':(F(5,2), F(4,5), F(3487276,1000000)),
 'D':(F(5,2), F(1), F(3656195,1000000)),
 'E':(F(13,5),F(41,5),F(10777513,1000000))}
three={'F':F(63,8),'G':F(1)}

def det(x,y,z):
    a,b,c=x
    d,e,f=y
    g,h,k=z
    return a*(e*k-f*h)+b*(f*g-d*k)+c*(d*h-e*g)
def vertices():
    # Strip parameters satisfy 0 <= a,b <= T and -H <= c <= 2T.
    # The planes include every equality c+d = u+v
    # for d in {0,H}, u in {0,a,T}, v in {0,b,T}.
    planes={(1,0,0,F(0)),(1,0,0,T),(0,1,0,F(0)),(0,1,0,T)}
    edges=[(0,F(0)),(1,F(0)),(0,T)]
    for (i,u),(j,v),d in product(edges,edges,(F(0),H)):
        planes.add((-i,-j,1,u+v-d))
    seen=set()
    for rows in combinations(sorted(planes),3):
        a,b,c,z=zip(*rows)
        K=det(a,b,c)
        if K==0:
            continue
        x,y,t=det(z,b,c)/K,det(a,z,c)/K,det(a,b,z)/K
        if 0<=x<=T and 0<=y<=T and -H<=t<=2*T:
            seen.add((x,y,t))
    return sorted(seen)

def points(a,b,c):
    P=(0,a,T)
    Q=(0,b,T)
    S=(c,c+H)
    pairs=set(product(P,Q))
    pairs.update((u,s-u) for u,s in product(P,S))
    pairs.update((s-v,v) for v,s in product(Q,S))
    return sorted((u-a,v-b) for u,v in pairs if 0<=u<=T and 0<=v<=T and c<=u+v<=c+H)

def verify_one(p,lam,rho,limit):
    A,B=F(1,2)+4*lam,16*rho
    def loss(x):
        return abs(x)-x*x/2
    def cost(u,v,x,y):
        return 1-loss(u)-loss(v)+A*((u-x)**2+(v-y)**2)+B*(u+v-x-y)**2
    def line(u,v):
        return 2*(A*u+B*(u+v)),2*(A*v+B*(u+v))
    def candidates():
        # Only the final inequality on all points matters.
        yield from p
        for (u,v),q in combinations(p,2):
            x,y=q[0]-u,q[1]-v
            a,b=line(x,y)
            k=(cost(*q,u,v)-cost(u,v,u,v))/(a*x+b*y)
            yield u+k*x,v+k*y
        for (u,v),q,r in combinations(p,3):
            a,b=line(q[0]-u,q[1]-v)
            d,e=line(r[0]-u,r[1]-v)
            z=a*e-b*d
            if z:
                c=cost(*q,0,0)-cost(u,v,0,0)
                f=cost(*r,0,0)-cost(u,v,0,0)
                yield (c*e-b*f)/z,(a*f-c*d)/z
    assert p
    for x,y in candidates():
        if all(cost(u,v,x,y)<=limit for u,v in p):
            return x,y
    raise AssertionError((p,lam,rho,limit))

def geometry():
    assert T*T*2>1
    Z=vertices()
    P=[points(*s) for s in Z]
    for key,params in fork.items():
        for p in P:
            verify_one(p,*params)
        print(key,len(Z),'parameter vertices,',sum(map(len,P)),'planar vertices, bound',params[-1])

nodes=sorted(2**i*3**j for i in range(7) for j in range(5))
def W(t):
    return F((424,1482,784,1044,784,1482)[t%6],1000)
def table():
    types={1:'AEF',2:'AB',3:'ACG',6:'B',9:'ADG',18:'B',27:'ADG',54:'B',81:'AD',162:'B'}
    rows=[]
    for t in nodes:
        for key in types.get(t,'A' if 4*t in nodes else ''):
            if key in fork:
                lam,rho,M=fork[key]
                coeff={t:rho,2*t:lam,4*t:F(1)}
            else:
                w=three[key]
                coeff={t:w/9,3*t:F(1)}
                M=F(8,9)+((1+w)*F(577351,1000000)-F(2,3))**2/(3*w+1)
            assert set(coeff)<=set(nodes)
            rows.append((t,key,coeff,M))
    assert len(rows)==len(nodes)==35
    A=[[r[2].get(t,F(0)) for r in rows]+[W(t)/t] for t in nodes]
    for i in range(len(nodes)):
        j=next(j for j in range(i,len(nodes)) if A[j][i])
        A[i],A[j]=A[j],A[i]
        A[i]=[v/A[i][i] for v in A[i]]
        for j in range(len(nodes)):
            if i!=j and A[j][i]:
                A[j]=[x-A[j][i]*y for x,y in zip(A[j],A[i])]
    y=[row[-1] for row in A]
    assert min(y)>0
    for t in nodes:
        assert sum(m*r[2].get(t,F(0)) for m,r in zip(y,rows))==W(t)/t
    return list(zip(rows,y))
def verify_table():
    rows=table()
    for (t,key,_,_),y in rows:
        print(t,key,y)
    L=1-sum(W(t)/t for t in nodes)/3
    assert L==F(59,7200)
    C=L+sum(y*r[3] for r,y in rows)/3
    assert C<F(88973,100000)
    assert L+sum(y for r,y in rows)/3<=1
    print('Coefficient before errors',C,float(C))
    B=F(1223,1000)
    gap=F(657,100)*F(2999,3000)*F(99999,100000)/(2*F(987,100))-B*B*F(88974,100000)/4
    assert gap>F(9,1000000)
    assert 8*B*B<13*F(99999,100000)
    print('Margin after errors',gap,float(gap))

if __name__=='__main__':
    geometry()
    verify_table()
