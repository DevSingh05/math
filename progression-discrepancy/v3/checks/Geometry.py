from itertools import product,combinations
from fractions import Fraction as F
from math import lcm
# All lengths on the integer mesh in both the plane and parameter arrangement
D=2000000
T=1414214
H=D//2
R=422649
offsets=(0,R,H-R,H)
expr=((0,0),(1,0),(0,T))
def arrangement():
    # Freeze z on an active plane f(a,b), then intersect the boundaries in 2D
    graph={(i,j,p+q-d) for (i,p),(j,q),d in product(expr,expr,offsets)}
    vertices=set()
    axis={(1,0,0),(0,1,0),(1,0,T),(0,1,T)}
    for i,j,k in graph:
        sides=axis|{(i-x,j-y,w-k) for x,y,w in graph}
        for (x,y,c),(u,v,d) in combinations(sides,2):
            determinant=x*v-u*y
            if determinant==0:continue
            assert abs(determinant)==1
            a=(v*c-y*d)//determinant
            b=(x*d-u*c)//determinant
            z=i*a+j*b+k
            if 0<=a<=T and 0<=b<=T and -H<=z<=2*T:
                vertices.add((a,b,z))
    return vertices
def polygon(a,b,z):
    h=z-a-b
    xs=[-a,0,T-a]
    ys=[-b,0,T-b]
    result=set()
    # Parametrize each of the four diagonal levels by x and take their cuts
    for d in offsets:
        s=h+d
        for x in xs+[s-y for y in ys]:
            y=s-x
            if -a<=x<=T-a and -b<=y<=T-b:result.add((s,x-y))
    for x,y in product(xs,ys):
        if h<=x+y<=h+H:result.add((x+y,x-y))
    return h,sorted(result)
def verify(lam,p,cap):
    rho=F(9,5)
    k=F(189,1000)
    # Coordinates are the integer sum and difference of the two displacements
    coeff=(F(1,4)+2*lam+16*rho,F(1,4)+2*lam,16*rho*k,p*16*rho,cap)
    B=lcm(4,*(v.denominator for v in coeff))
    P,Q,c,w,m=[int(v*B) for v in coeff]
    ring=arrangement()
    count=trips=0
    minimum=F(100)
    for params in ring:
        h,points=polygon(*params)
        n=len(points)
        count+=n
        trips+=n**3
        charges=[B*(D**2-D*max(abs(i),abs(j)))+B//4*(i*i+j*j)+c*D*min(i-h,h+H-i,R) for i,j in points]
        # Find a common centre as a rational pair with a shared denominator.
        # Accept only after checking the sign of each ungrouped triple.
        def norm(x,y):return P*x*x+Q*y*y
        def bisector(a,b):
            i,j=points[a]
            x,y=points[b]
            z=norm(x,y)-norm(i,j)+charges[b]-charges[a]
            return 2*P*(x-i),2*Q*(y-j),z
        def centres():
            for i,j in points:yield i,j,1
            for a,b in combinations(range(n),2):
                i,j=points[a]
                x,y=points[b]
                dx,dy=x-i,y-j
                t=norm(dx,dy)
                f=t+charges[b]-charges[a]
                if 0<=f<=2*t:yield i*2*t+f*dx,j*2*t+f*dy,2*t
            for a,b,g in combinations(range(n),3):
                x,y,r=bisector(a,b)
                u,v,s=bisector(a,g)
                if x*v!=y*u:yield r*v-y*s,x*s-u*r,x*v-y*u
        def test():
            for x,y,t in centres():
                slack=[(m*D*D-ch)*t*t-norm(i*t-x,j*t-y) for ch,(i,j) in zip(charges,points)]
                if min(slack)<0:continue
                # Ignore the nonpositive triples once all individual slacks pass.
                # By reversal symmetry of Delta this tests both orientations.
                for a in range(11):
                    if all(w*(j-i)*(l-j)*t*t*20<=a*(slack[I]+slack[L])+(20-2*a)*slack[J]
                        for (I,(i,_)),(J,(j,_)),(L,(l,_)) in combinations(enumerate(points),3) if i<j<l):
                        return F(min(slack),B*D*D*t*t)
            raise RuntimeError(params)
        minimum=min(minimum,test())
    print(lam,p,cap,len(ring),count,trips,'minimum single slack',float(minimum))
    assert (len(ring),count,trips)==(292,2818,366730)
verify(F(22334183,8952363),F(2108000,8952363),F(4386301,10**6))
verify(F(10205491,4089351),F(975733,4089351),F(4386948,10**6))
