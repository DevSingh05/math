"""Independent late-table check. Work in x=t^2, x^3-x^2+2x-1=0.

We enumerate subunit rows by subtracting whole objects in a fixed order.
All checks use integer arithmetic; no enumeration bound is presumed.
"""
from itertools import product
from collections import Counter
from functools import lru_cache

O, I, X, X2 = (0,0,0), (1,0,0), (0,1,0), (0,0,1)
T = (1,-1,1)

def diff(x,y):
    return tuple(a-b for a,b in zip(x,y))

def mul(x,y):
    x0,x1,x2=x
    y0,y1,y2=y
    u=x1*y2+x2*y1
    v=x2*y2
    # x^3=1-2x+x^2, x^4=1-x-x^2
    return (x0*y0+u+v, x0*y1+x1*y0-2*u-v, x0*y2+x1*y1+x2*y0+u-v)

# Strict growth of x^3−x^2+2x−1 gives a single positive root.
den=10**10
lo=5698402909
def pol(q):
    return q**3-q*q*den+2*q*den**2-den**3

assert pol(lo)<0<pol(lo+1)
assert mul(T,T)==X and mul(T,X)==diff(I,X)

def lower(e):
    a,b,c=e
    return a*den**2+b*den*(lo+(b<0))+c*(lo+(c<0))**2

def positive(e):
    assert e==O or lower(e)>0 or lower(tuple(-x for x in e))>0
    return lower(e)>0

def budget(weights, left=I):
    if not weights:
        yield left,()
        return
    assert positive(weights[0])
    n=0
    while left==O or positive(left):
        for rest,counts in budget(weights[1:],left):
            yield rest,(n,)+counts
        left=diff(left,weights[0])
        n+=1

def table(x,y,u,v):
    return (x,y,u,v,mul(x,y),mul(u,y),mul(x,v),mul(u,v))

@lru_cache(None)
def rows(weights):
    # Meet in the middle on the 8 unknown multiplicities.
    prev={}
    for left,counts in budget(weights[:4]):
        prev.setdefault(left,[]).append(counts)
    found=[]
    for left,counts in budget(weights[4:]):
        found.extend(t+counts for t in prev.get(diff(I,left),[]))
    return tuple(found)

def tables():
    out=set()
    for a in (X,diff(I,X)):
        b=diff(I,a)
        w=mul(a,b)
        for E in (0,1):
            u=diff(T,a) if E else T
            assert u==diff(diff(I,w),a if E else O)
            ub=mul(u,b)
            for delta,D,r in [(1,0,0),(1,0,1),(0,1,0),(0,0,1),(0,1,2)]:
                k=D+2*delta
                rem=I
                for t in [u]*r+[w]*k:
                    rem=diff(rem,t)
                for v,_ in budget((a,b),rem):
                    if v[2]==0:continue
                    M=table(a,b,u,v)
                    R=rows(M)
                    if not any(x[5:]==(1,0,0) for x in R):continue
                    if not any(x[5:]==(r+delta,1,0) for x in R):continue
                    out.add(("III",E,M))
            if E:continue
            for v0,(i,j) in budget((a,b),diff(I,ub)):
                if v0==O:
                    for v,_ in budget((a,b,u,w,ub)):
                        if v[2]==0 or not positive(diff(I,v)):continue
                        M=table(a,b,u,v)
                        if any(x[4:]==(i+j,0,0,0) for x in rows(M)):
                            out.add(("V",E,M))
                elif v0[2]:
                    M=table(a,b,u,v0)
                    if any(x[4:]==(i+j,0,1,0) for x in rows(M)):
                        out.add(("IV",E,M))
    return out

def check():
    C=tables()
    assert Counter(c for c,_,_ in C)=={"III":10,"V":8}
    first=[]
    end=[]
    for c,E,M in C:
        R=rows(M)
        if not all(any(col) for col in zip(*R)):continue
        first.append((c,E,len(R)))
        for row in R:
            if row[4:]==(2,0,0,0):
                assert row==(0,0,1,1,2,0,0,0)
                assert len(R)==39
                assert all(x[5]!=2 or x[7]!=0 for x in R)
        if E:continue
        r3=[r for r in R if r[4:]==(0,1,0,0)]
        if not r3:continue
        assert r3==[(0,1,0,0,0,1,0,0)]
        a,b,u,v=M[:4]
        assert (a,b,u)==(diff(I,X),X,T)
        assert v in (T,X2,mul(X,X2))
        assert all(r[4]<2 or r[6]+r[7] for r in R)
        assert all(r[5]!=2 or r[6]+r[7] for r in R)
        assert {r for r in R if not (r[3]+r[6]+r[7])}=={
             (1,1,0,0,0,0,0,0),(0,1,0,0,0,1,0,0),(0,0,1,0,1,0,0,0)}
        atq=[r for r in R if r[3]==1 and r[6:]==(0,0)]
        assert atq and all(r[2]==0 and r[4]==1 for r in atq)
        sums={r[0]+r[1] for r in atq if r[5]==0}
        nextk={r[4] for r in R if r[6:]==(1,0)}
        assert sums and nextk and not sums&nextk
        end.append((c,v,sums,nextk))
    print('Generated:',len(C),'Complete:',sorted(first))
    print('Final incompatible counts:', sorted(end))
    assert len(first)==13 and len(end)==6

if __name__=='__main__':
    if not __debug__: raise RuntimeError("Run with assertions.")
    check()
