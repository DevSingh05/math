"""Exact checks of arbitrary orders on a finite tree of selector segments."""
from fractions import Fraction as F
from itertools import permutations
from math import comb

if not __debug__:
    raise RuntimeError("Enable assertions.")

def masses(p):
    a = [F(0)]
    for t in p:
        a = a + [x+t for x in a]
    return a

def cdf(n,d):
    return F(sum(comb(n,j) for j in range(max(0,min(n,d)+1))),2**n)

def check(groups, sizes):
    n = sum(map(len,groups))
    rates = sum(groups,[])
    p, color = [F(1)], [0]
    m, offset = 0,0
    for g,b in zip(groups,sizes):
        old = p
        for q in g:
            p = [x*y for x in p for y in (1-q,q)]
            color = [x|y for x in color for y in (0,1<<offset)]
            offset += 1
        step = 1 << len(g)
        mask = masses(p)
        table = {}
        for d in range(-1,m+b+1):
            if not m:
                table[d] = [min(cdf(b,d),x) for x in mask]
            else:
                avg = [sum(comb(b,i)*r[min(m,max(-1,d-i))][u] for i in range(b+1))/(2**b) for u in range(1<<len(old))]
                cyl = [sum(((1<<step)-1) << (step*j) for j in range(len(old)) if u>>j&1) for u in range(len(avg))]
                table[d] = [min(t+mask[v&~c] for t,c in zip(avg,cyl)) for v in range(len(mask))]
        r = table
        m += b
    for d,row in r.items():
        allsets = range(1<<n)
        hit = [sum(1<<j for j,t in enumerate(color) if t&v) for v in allsets]
        left = [(row[-1]-row[h])/(1-mask[h]) for h in hit]
        for a in allsets:
            for i in range(n):
                if a>>i&1:continue
                after = a|(1<<i)
                z = (left[a]-(1-rates[i])*left[after])/rates[i]
                assert left[a] >= left[after] and z >= left[a] and z <= 1
                for j in range(n):
                    if j==i or a>>j&1:continue
                    assert z >= (left[a|(1<<j)]-(1-rates[i])*left[after|(1<<j)])/rates[i]
        for order in permutations(range(n)):
            for length in range(n+1):
                a = 0
                allocation = [0]*len(color)
                for i in order[:length]:
                    h = hit[a]
                    a |= 1<<i
                    u = hit[a]
                    z = (row[u]-row[h])/(mask[u]-mask[h])
                    for j in range(len(color)):
                        if (u&~h)>>j&1: allocation[j] = z*p[j]
                for j,t in enumerate(color):
                    if not t&a: allocation[j] = left[a]*p[j]
                assert sum(allocation) == row[-1]
                assert all(x<=y for x,y in zip(masses(allocation),row))
    print('Segment sizes',sizes,'list groups',list(map(len,groups)),'degrees',len(r),'passed')
if __name__=='__main__':
    a,b,c = F(1,3),F(2,5),F(5,7)
    check([[a],[b],[c]],[3,2,4])
    check([[c],[a],[b]],[2,4,3])
    check([[a],[b,c]],[3,4])
    check([[a,b],[c]],[3,4])
