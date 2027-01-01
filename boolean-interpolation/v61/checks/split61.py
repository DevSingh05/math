"""Exact orbit averages in the disjoint rank recursion. Requires Python 3."""
from itertools import product
from math import comb

if not __debug__:
    raise RuntimeError("Keep assertions enabled.")

def ranks(n,j):
    """Each subset is a bit mask of the 2^n sites. Return ordinary and twice capped rank."""
    N=1<<n
    rows=[sum(1<<m for m in range(N) if not m&~x and m.bit_count()<=j) for x in range(N)]
    out=[0]*(1<<N)
    cap=[0]*(1<<N)
    for a in range(1,len(out)):
        rem=a
        piv={}
        opt=a.bit_count()
        while rem:
            bit=rem&-rem
            rem-=bit
            v=rows[bit.bit_length()-1]
            opt=min(opt,1+cap[a^bit])
            while v:
                i=v.bit_length()
                if i not in piv:
                    piv[i]=v
                    break
                v^=piv[i]
        out[a]=len(piv)
        cap[a]=min(opt,2*out[a])
    return out,cap

def orbits(n):
    """Partition all subsets under the affine group by generators."""
    N=1<<n
    perms=[tuple(x^(1<<i) for x in range(N)) for i in range(n)]
    perms+=[tuple(x^(((x>>i)&1)<<j) for x in range(N)) for i,j in product(range(n),repeat=2) if i!=j]
    seen=set()
    ans=[]
    for a in range(1<<N):
        if a in seen:
            continue
        seen.add(a)
        block=[a]
        for b in block:
            for g in perms:
                c=sum(1<<g[i] for i in range(N) if b>>i&1)
                if c not in seen:
                    seen.add(c)
                    block.append(c)
        ans.append(block)
    assert len(seen)==1<<N
    return ans

for r in (1,2,3):
    groups=orbits(r)
    checks=0
    for j in range(r+1):
        for h,(lo,hi,glue) in enumerate(zip(ranks(r,j-1),ranks(r,j),ranks(r+1,j)),start=1):
            D=h*comb(r,j)
            for group in groups:
                assert len({(lo[x],hi[x]) for x in group})==1
            for x in range(len(hi)):
                for group in groups:
                    y=group[0]
                    loss=sum(hi[x]+hi[t]-glue[x|(t<<(1<<r))] for t in group)
                    assert 0<=loss*D<=len(group)*(hi[x]-lo[x])*(hi[y]-lo[y])
                    checks+=1
    print(r,"child bits,",len(groups),"affine orbits,",checks,"conditional overlap inequalities")
