"""Independent integer verification using the regular reference Gram matrix.

Pass --coarse before the filename to verify the separate 1/20 certificate.
Vertex records contain squared lengths in the order AB, AC, AD, BC, BD, CD.
Requires Python 3.8 or newer, with assertions enabled.
"""
from itertools import permutations
from collections import Counter
from math import isqrt
from pathlib import Path
from hashlib import sha256
import argparse

D=2500*2**75

def roots():
    orders=[(1,)+tail for tail in permutations([2,3,4,5])]
    orders.extend((5,1)+tail for tail in permutations([2,3,4]))
    for sigma in orders:
        def make_chain(low):
            row=[D]*6
            for edge in sigma:
                row[edge]=low
                yield tuple(row)
        a=list(make_chain(2401*(D//2500)))
        b=list(make_chain(0))
        for i in range(5):yield tuple(a[:i+1]+b[i:])

def gram(side):
    """16 times the actual Gram form in reference coordinates."""
    A,B,C,D0,E,F=side
    i,j,k=A+F,B+E,C+D0
    return j+k-i,C-D0,B-E,i+k-j,A-F,i+j-k

def apply(g,p):
    a,b,c,d,e,f=g
    x,y,z=p
    return a*x+b*y+c*z,b*x+d*y+e*z,c*x+e*y+f*z

def dot(p,q):
    return p[0]*q[0]+p[1]*q[1]+p[2]*q[2]

def test_map(cell,args,coefficient):
    L,P,x,y,z,*imgs=args
    assert len(imgs)==12
    n=x,y,z
    nn=dot(n,n)
    assert nn>0
    assert 0<=L<=10000 and 0<P
    shortest=min(min(lengths) for lengths in cell)
    assert L<=isqrt(shortest*10**8//D)
    assert 1014612*10000+coefficient*(10000-L)<=isqrt(P*10**20//160000)
    for i in range(0,12,3):
        a,b,c=imgs[i:i+3]
        assert min(a+b+c,a-b-c,b-a-c,c-a-b)>=-1000
    # Map times 4000. The constant translation cancels.
    total=[sum(imgs[j::3]) for j in range(3)]
    X,Y,Z=[tuple(2*(imgs[j]+imgs[3*i+j])-total[j] for j in range(3))
             for i in (1,2,3)]
    p=100*P
    for lengths in cell:
        G=gram(lengths)
        g,h,j=apply(G,X),apply(G,Y),apply(G,Z)
        a=dot(g,X)-p*G[0]
        b=dot(g,Y)-p*G[1]
        c=dot(g,Z)-p*G[2]
        d=dot(h,Y)-p*G[3]
        e=dot(h,Z)-p*G[4]
        f=dot(j,Z)-p*G[5]
        K=(a,b,c,d,e,f)
        adj=(d*f-e*e,c*e-b*f,b*e-c*d,a*f-c*c,b*c-a*e,a*d-b*b)
        assert nn*(a+d+f)>dot(n,apply(K,n))
        assert dot(n,apply(adj,n))>0

def verify(path,coarse):
    count=Counter()
    coefficient=50000 if coarse else 51731
    bound=25 if coarse else 24
    pending=list(roots())[::-1]
    assert len(pending)==150
    digest=sha256()
    with open(path,'rb') as source:
        for line in source:
            digest.update(line)
            cell=pending.pop()
            op,*v=map(int,line.split())
            count[op]+=1
            if op==0:
                i,j=v
                assert 0<=i<j<6
                sums=[a+b for a,b in zip(cell[i],cell[j])]
                assert all(t%2==0 for t in sums)
                center=tuple(t//2 for t in sums)
                for k in (j,i):
                    child=list(cell)
                    child[k]=center
                    pending.append(child)
            elif op==1:
                assert len(v)==3
                assert all(dot(v,apply(gram(s),v))<0 for s in cell)
            elif op==2:
                u,w=v
                for _,a,b,c,d,_ in cell:
                    for f,g,r in ((a,c,u),(b,d,w)):
                        # Four times squared height plus the tangent error.
                        H4=4*D*f-(D+f-g)**2
                        H4up=H4*10**10+(100000*(g-f)-D*r)**2
                        assert 10000*H4up<4*bound*bound*D*D*10**10
            elif op==3:
                test_map(cell,v,coefficient)
            else:
                assert not coarse and op==4 and v in ([0],[1])
                fixed=set()
                for row in cell:
                    _,a,b,c,d,e=row
                    apex=(a,b) if v==[0] else (c,d)
                    base=(c,d,e) if v==[0] else (a,b,e)
                    assert min(apex)*100>=99*D
                    assert 100*(max(base)-min(base))<=D
                    assert 280725*D<=min(base)*10**6<=300724*D
                    fixed.update(i for i,x in enumerate(base) if x!=min(base))
                assert len(fixed)<3
    assert not pending and sum(count.values())==150+2*count[0]
    print('SHA-256',digest.hexdigest())
    print('PASS independent Gram replay',coefficient,'millionths',dict(count))
if __name__=='__main__':
    if not __debug__:raise SystemExit('Assertions required')
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--coarse',action='store_true')
    parser.add_argument('file',nargs='?',default=Path(__file__).with_name('coverage.txt'))
    args=parser.parse_args()
    verify(args.file,args.coarse)
