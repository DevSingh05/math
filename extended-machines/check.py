"""Finite consistency checks for bounded insertion rank and pop rank.
Run with Python 3.10 or newer. Uses only the standard library.
"""
from itertools import permutations, product, combinations
from functools import cache

def reduce_order(p):
    return tuple(sorted(p).index(x)+1 for x in p)

def allowed(a,r,forbid):
    return all(sum(b<x for b in a[:i])<r for i,x in enumerate(a)) and not any(
        reduce_order(part) in forbid
        for m in {len(p) for p in forbid}
        for part in combinations(a,m))

def literal(n,r,s,forbid):
    """Allow arbitrary schedules, arbitrary insertion positions and bypass."""
    @cache
    def go(a,x):
        if not a and x>n: return {()}
        result=set()
        if x<=n:
            result.update((x,)+p for p in go(a,x+1))
            for i in range(len(a)+1):
                b=a[:i]+(x,)+a[i:]
                if allowed(b,r,forbid): result.update(go(b,x+1))
        for i in range(min(len(a),s)):
            result.update((a[i],)+p for p in go(a[:i]+a[i+1:],x))
        return result
    return go((),1)

def events(p):
    read=0
    ans=[]
    for x in p:
        if x>read:
            ans.extend(range(read+1,x))
            read=x
        else: ans.append(-x)
    return tuple(ans)

def slot_vectors(w,r,s):
    h=0
    domains=[]
    for a in w:
        domains.append(range(min(r,h+1) if a>0 else min(s,h)))
        h+=1 if a>0 else -1
    return product(*domains)

def replay(w,J):
    a=[]
    for y,j in zip(w,J):
        if y>0: a.insert(j,y)
        elif a.pop(j)!=-y:return False
    return True

def tracker(w,J):
    """Try sets of older tokens. Membership of younger tokens is forced."""
    seen=set()
    pairs=set()
    for t,x in enumerate(w):
        if x<0:
            seen.remove(-x)
            continue
        surviving=[]
        for init in combinations(seen,J[t]):
            A=set(init)
            guessed=set()
            for y,j in zip(w[t+1:],J[t+1:]):
                if y==-x:
                    if len(A)==j:surviving.append(guessed)
                    break
                if y>0:
                    if j<=len(A):
                        A.add(y)
                        guessed.add((y,x))
                else:
                    if j==len(A) or ((-y in A)!=(j<len(A))):break
                    A.discard(-y)
        if not surviving:return None
        assert all(S==surviving[0] for S in surviving)
        pairs.update(surviving[0])
        pairs.update((x,y) for y in w[t+1:w.index(-x)] if y>0 and (y,x) not in surviving[0])
        seen.add(x)
    return frozenset(pairs)

def conforms(w,pairs,r,forbid):
    a=set()
    for x in w:
        if x>0:
            a.add(x)
            b=tuple(sorted(a,key=lambda u:sum((v,u) in pairs for v in a)))
            assert all((u,v) in pairs for u,v in combinations(b,2))
            if not allowed(b,r,forbid):return False
        else:a.remove(-x)
    return True

def codes(n,r,s):
    """Generate by padded registers, retaining the unlabelled word."""
    k=max(r,s)
    shapes={}
    def go(reg,stack,x,p,W,last_push):
        if len(p)==n:
            assert p not in shapes or shapes[p]==W
            shapes[p]=W
            return
        if x<=n:
            for j in range(r):
                if j and not reg[j-1]:continue
                z=reg[:j]+(x,)+reg[j:]
                go(z[:-1],stack+(z[-1],),x+1,p,W+'U',j)
        if stack:
            z=reg+(stack[-1],)
            for j in range(s):
                if last_push is not None and (j!=0 or last_push!=0):continue
                if z[j]:
                    go(z[:j]+z[j+1:],stack[:-1],x,p+(z[j],),W+'D',None)
    go((0,)*(k-1),(),1,(),'',None)
    return shapes


def remove(p,i):
    return reduce_order(p[:i]+p[i+1:])

def width(p):
    """Compare displacement, rank and the height after a record push."""
    suffix=max((1+sum(y<x for y in p[i+1:]) for i,x in enumerate(p)),default=0)
    high=max((x-i for i,x in enumerate(p)),default=0)
    h=peak=used=0
    for x in p:
        if x>used:
            h+=x-used
            used=x
            peak=max(peak,h)
        h-=1
    assert peak==high==suffix
    return peak

def main():
    assert __debug__, "Enable assertions"
    extra=((1,3,2),)
    tests=[(1,1,()),(2,2,()),(2,2,extra),(2,3,extra),(3,2,((2,1,3),)),(2,3,()),(3,3,())]
    for r,s,forbid in tests:
        totals=[]
        basis=[]
        widths=[]
        tries=0
        short=set()
        for n in range(7):
            accepted=literal(n,r,s,forbid)
            words=codes(n,r,s)
            assert accepted<=set(words)
            if not forbid:
                assert accepted==set(words)
            tracked=set()
            for p in permutations(range(1,n+1)):
                w=events(p)
                for J in slot_vectors(w,r,s):
                    tries+=1
                    pairs=tracker(w,J)
                    assert (pairs is not None)==replay(w,J)
                    if pairs is not None and conforms(w,pairs,r,forbid):
                        tracked.add(p)
            assert accepted==tracked
            obs={p for p in permutations(range(1,n+1))
                 if p not in accepted and all(remove(p,i) in short for i in range(n))}
            lifted={(i,)+tuple(x+(x>=i) for x in p) for p in short for i in range(1,n+1)}
            assert obs<=lifted and len(lifted)==n*len(short)
            if (r,s,forbid)==(2,2,extra):
                if n==5:
                    assert (5,1,3,2,4) not in accepted
                    assert (5,1,3,2,4) in words
                if n==6:
                    beta=(4,1,6,2,3,5)
                    assert beta in obs
                    for i,labels in enumerate(("010110",)*3+("001010",)*2+("010110",)):
                        p=remove(beta,i)
                        J=tuple(map(int,labels))
                        w=events(p)
                        assert len(w)==len(J)
                        assert J in slot_vectors(w,r,s)
                        assert replay(w,J) and conforms(w,tracker(w,J),r,forbid)
            totals.append(len(accepted))
            basis.append(len(obs))
            widths.append(max(map(width,obs),default=0))
            short=accepted
        print((r,s,forbid),'outputs',totals,'basis',basis,'widths',widths,'slot tests',tries)

if __name__=="__main__":
    main()
