from geometry_check import F,solve
from math import gcd
def B3(g):
    d=F(577351,1000000)
    return F(8,9)+((1+g)*d-F(2,3))**2/(3*g+1)
rows4={
    'A':(F(3,5),F(3,25),1347424),
    'B':(F(1,2),F(1,10),1254273),
    'C':(F(5,2),F(4,5),3487276),
    'D':(F(5,2),F(1),3656195),
    'E':(F(13,5),F(41,5),10777513)}
indices=[2**i*3**j for i in range(7) for j in range(5)]
def verify(is_conditional):
    mtx=[];bounds=[]
    for t in indices:
        if 4*t not in indices: continue
        if t==1: choices='AEF'
        elif t==2: choices='AB'
        elif t==3: choices='ACG'
        elif t in [6,18,54,162]: choices='B'
        elif t in [9,27]: choices='ADG'
        elif t==81: choices='AD'
        else: choices='A'
        for r in choices:
            if r in 'ABCDE':
                lam,rho,c=rows4[r]
                if is_conditional and t==1:
                    c={'A':1339945,'E':4316566}[r]
                    bound=F(c,10**6)+F(4,5)*rho
                else: bound=F(c,10**6)
                row={t:rho,2*t:lam,4*t:F(1)}
            else:
                w={'F':F(63,8),'G':F(1)}[r]
                bound=B3(w/5)+F(7,10) if is_conditional and t==1 else B3(w)
                row={t:w/9,3*t:F(1)}
            mtx.append([row.get(k,0) for k in indices])
            bounds.append(bound)
    assert len(mtx)==35
    # Solve for the values of v at the intersection of all 35 affine planes.
    v=solve(*[r+[b] for r,b in zip(mtx,bounds)])
    def target(k):
        g=gcd(k,6)
        a=F({1:1474,2:772,3:1109,6:399}[g],1000)
        b=F({1:1482,2:784,3:1044,6:424}[g],1000)
        return (4*a+b)/(5*k) if is_conditional else a/k
    y=solve(*[list(r)+[target(k)] for r,k in zip(zip(*mtx),indices)])
    assert min(y)>0
    rem=1-sum(target(k) for k in indices)/3
    assert rem+sum(y)/3<=1
    total=rem+sum(x*target(k) for x,k in zip(v,indices))/3
    assert total==rem+sum(t*b for t,b in zip(y,bounds))/3
    expected=F(8071111298936809057577600510711,9008334602437500000000000000000) if is_conditional else F(13197639750301403064507791509,14831632575000000000000000000)
    assert expected==total
    print('conditional',is_conditional,'minimum multiplier',min(y),'remainder',rem,'upper',total)
verify(False)
verify(True)
