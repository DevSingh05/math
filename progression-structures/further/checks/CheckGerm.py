"""Check the 24 short power-series obstructions by composing words directly.

Input consists of the three images in each line, optionally with further
columns. Zero-based symbols stand for letters A, B, C. To encode an exponent
i*a+j*b use i*BASE+j. Every full word has length at most 8^3 before coding.
All products used here involve at most four such lengths. The large base
therefore gives unique integer coordinates, without carries.
"""
from itertools import permutations,product
from collections import Counter
from functools import cmp_to_key
import sys

BASE=4096
def cmp(u,v):
    i,j=divmod(u,BASE)
    m,n=divmod(v,BASE)
    # Sign of (i-m)*sqrt(17)+j-n-3*(i-m).
    p=i-m
    q=j-n-3*p
    if p==0:return (q>0)-(q<0)
    if p<0:return -cmp(v,u)
    return 1 if q>=0 or 17*p*p>q*q else -1

def orderdet(images,weights):
    polys=[]
    for w in images:
        cols=[[],[],[]];d=0
        for r in w:
            j=int(r)
            cols[j].append(d)
            d+=weights[j]
        polys.append(cols)
    det=Counter()
    for p in permutations(range(3)):
        sgn=1 if p in [(0,1,2),(1,2,0),(2,0,1)] else -1
        for exps in product(*(row[col] for row,col in zip(polys,p))):
            det[sum(exps)]+=sgn
    return min((e for e,c in det.items() if c),key=cmp_to_key(cmp))

def degree(h):
    i,j=divmod(h,BASE)
    return (i,j)

def weight(w):
    return BASE*w.count("0")+len(w)-w.count("0")

def polypair(w,initial):
    p=Counter();pos=0
    for c in w:
        if initial[int(c)]:p[pos]+=1
        pos+=BASE if c=="0" else 1
    return p

def shift(p,m):
    return Counter({e+m:c for e,c in p.items()})

def factor(p,h):
    r=p.copy()
    r.subtract(shift(p,h))
    return r

def witness(words):
    assert words[0] in {"12122121","21211212"}
    assert all(sorted(w)==list("0111222") for w in words[1:])
    assert words[1][0]!=words[2][0] and "0" not in (words[1][0],words[2][0])
    initial=(int(words[0][0]==words[1][0]),1,0)
    at=["0","1","2"]; total=0
    for j in (1,2,3):
        total+=orderdet(words,list(map(weight,at)))
        at=["".join(at[int(i)] for i in w) for w in words]
        x,y,z=map(weight,at)
        assert y==z
        A,B,C=[polypair(w,initial)for w in at]
        H=factor(A,y)
        H.subtract(factor(C,x))
        B.subtract(C)
        D=factor(B,y)
        assert abs(D[0])==1
        def retained(e):
            i,k=degree(e)
            return (4*i+k)%(2**j)==0
        # Compute the coefficient at each exponent of H times the
        # projected D minus D times the projected H.
        chk=Counter()
        for p,q,sign in [(H,D,1),(D,H,-1)]:
            for e in q:
                if q[e] and retained(e):
                    for h in p:
                        if p[h]:chk[h+e]+=sign*p[h]*q[e]
        if any(chk.values()):
            lo=min((e for e,c in chk.items() if c),key=cmp_to_key(cmp))
            if cmp(lo,total)<=0:
                return j,degree(total),degree(lo),chk[lo]

def main():
    groups=Counter()
    for line in sys.stdin:
        W=tuple(line.split()[:3])
        if W[0] not in ("12122121","21211212"):continue
        rev="forward"
        t=witness(W)
        if t is None:
            rev="reverse"
            t=witness(tuple(w[::-1]for w in W))
        assert t and abs(t[3])>=1
        print(" ".join(W),rev,*t)
        groups[t[0]]+=1
    print(sorted(groups.items()))
    assert groups=={1:16,3:8}

if __name__=="__main__":main()
