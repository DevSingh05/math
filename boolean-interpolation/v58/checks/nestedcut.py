"""Exact tests of the nested rank recursion and its cut representation.

All test distributions are finite. They check the algebra, not a normal
approximation. Run with cuts.py from this directory.
"""
from fractions import Fraction as Q
from math import comb, prod, lcm
from pathlib import Path
from itertools import product, count
import sys

if not __debug__:
    raise RuntimeError("Run without optimization.")
sys.path.insert(0, str(Path(__file__).resolve().parent))
from cuts import max_flow


def mass_law(h, ps, bits):
    n = tuple(min(i, 1) if bits else i for i in h)
    result = {}
    for c in product(*(range(v+1) for v in n)):
        prob = Q(1)
        for t, p, m in zip(h, ps, c):
            if bits:
                prob *= 1-(1-p)**t if m else (1-p)**t
            else:
                prob *= comb(t,m)*p**m*(1-p)**(t-m)
        result[c] = prob
    assert sum(result.values()) == 1
    return result


def binomial(n):
    return [Q(comb(n,j),2**n) for j in range(n+1)]


def cdf(n,d):
    return sum(binomial(n)[:max(0,d+1)], Q(0))


def table(h,ps,sizes,bits):
    """Direct finite recursion, keeping every subset as a bit mask."""
    rates = {}
    m = 0
    for j,size in enumerate(sizes,1):
        law = mass_law(h[:j],ps,bits)
        values = [Q(0)]
        for a in law.values():
            values += [x+a for x in values]
        if j > 1:
            cylinders = [sum(1<<i for i,c in enumerate(law)
                             if (t>>parent[c[:-1]])&1)
                         for t in range(1<<len(parent))]
        now = {}
        for d in range(-1,m+size+1):
            if j == 1:
                now[d] = [min(cdf(size,d),a) for a in values]
            else:
                avg = [sum(w*rates[max(-1,min(m,d-i))][t]
                           for i,w in enumerate(binomial(size)))
                       for t in range(len(cylinders))]
                now[d] = [min(x+values[f&~c] for x,c in zip(avg,cylinders))
                          for f in range(len(values))]
                assert all(now[d][c]==x for x,c in zip(avg,cylinders))
            assert now[d][-1]==cdf(m+size,d)
            for f,v in enumerate(now[d]):
                for i,w in enumerate(law.values()):
                    if (f>>i)&1:
                        continue
                    inc = now[d][f|(1<<i)]-v
                    assert 0<=inc<=w
                    if d>=0:
                        assert inc>=now[d-1][f|(1<<i)]-now[d-1][f]
                    for k in range(i):
                        if not (f>>k)&1:
                            g = f|(1<<k)
                            assert inc>=now[d][g|(1<<i)]-now[d][g]
        parent = {c:i for i,c in enumerate(law)}
        rates,m = now,m+size
    return law,values,rates


def leq(a,b,bits):
    h,x = a
    k,y = b
    return all(i<=j and t<=u and (bits or i-t<=j-u)
               for i,j,t,u in zip(h,k,x,y))


def capacities(h,ps,sizes,bits,j,d,labels,weight,new,arcs):
    law = mass_law(h[:j],ps,bits)
    if j==1:
        y = next(new)
        arcs.append((y,1,weight*cdf(sizes[0],d)))
        for c,x in labels.items():
            arcs.append((x,y,weight*law[c]))
        return
    parent = {c[:-1]:None for c in law}
    for a in parent:
        parent[a] = next(new)
    for c,x in labels.items():
        arcs.append((x,parent[c[:-1]],weight*law[c]))
    for i,p in enumerate(binomial(sizes[j-1])):
        capacities(h,ps,sizes,bits,j-1,d-i,parent,weight*p,new,arcs)


def trial(hs,ps,sizes,degrees,weights,bits,constant,direct):
    laws = {h:mass_law(h,ps,bits) for h in hs}
    choices = [(h,c) for h,row in laws.items() for c in row if any(c)]
    new = count(2)
    arcs = []
    reward = Q(0)
    previous = None
    implications = [(a,b) for a in choices for b in choices
                    if a!=b and leq(a,b,bits)]
    hard = 1+sum(weights(h,i) for h in hs for i in range(len(degrees)))
    for i,d in enumerate(degrees):
        if not constant or not previous:
            nodes = {a:next(new) for a in choices}
            for a,b in implications:
                arcs.append((nodes[a],nodes[b],hard))
            if previous:
                for a in choices:
                    arcs.append((nodes[a],previous[a],hard))
            previous = nodes
        for h in hs:
            weight = weights(h,i)
            row = {c:nodes.get((h,c),1) for c in laws[h]}
            for c,x in row.items():
                reward += weight*laws[h][c]
                arcs.append((0,x,weight*laws[h][c]))
            capacities(h,ps,sizes,bits,len(sizes),d,row,2*weight,new,arcs)
    scale = lcm(*(v.denominator for _,_,v in arcs))
    cost,_ = max_flow([(i,j,int(scale*v)) for i,j,v in arcs],0,1)
    value = reward-Q(cost,scale)
    if direct:
        tables = {h:table(h,ps,sizes,bits) for h in hs}
        best = Q(0)
        for mask in range(1<<len(choices)):
            selected = {a for j,a in enumerate(choices) if mask&(1<<j)}
            if any(a in selected and b not in selected for a,b in implications):
                continue
            price = Q(0)
            for h in hs:
                law,masses,r = tables[h]
                f = sum(1<<i for i,c in enumerate(law) if (h,c) in selected)
                price += sum(weights(h,i)*(masses[f]-2*r[d][f])
                             for i,d in enumerate(degrees))
            best = max(best,price)
        assert value==best
    return value


def suite():
    # The higher scores have lower degrees. More raw hits shift the
    # conditional distribution toward the low scores.
    ntests = positive = 0
    for sizes,limit in [([4],4),([2,2],2),([3,2],2),([1,2,2],2)]:
        k = len(sizes)
        hs = [h for h in product(range(limit+1),repeat=k) if 0<sum(h)<=limit]
        for r in [1,2,4]:
            ps = [Q(r,5) if not j%2 else Q(2,3) for j in range(k)]
            for ds in [(3,2,1),(2,1,0),(1,0,-1)]:
                def weights(h,i):
                    return Q((3-i)**sum(h),3**sum(h))
                ans = [trial(hs,ps,sizes,ds,weights,b,c,b and c)
                       for b,c in [(False,False),(False,True),(True,True)]]
                assert ans[0]==ans[1]==ans[2]
                ntests += 1
                positive += ans[0]>0
    assert 0<positive<ntests
    print(ntests,"cut comparisons passed,",positive,"positive optima")


def main():
    law,mass,r = table((1,1),[Q(1,2)]*2,[1,2],True)
    mask = sum(1<<i for i,c in enumerate(law) if c[1])
    assert r[1][mask]==Q(1,2)
    separate = sum(w*min(Q(1,2),cdf(1,1-j)) for j,w in enumerate(binomial(2)))
    assert separate==Q(3,8)
    print("Shared parent",r[1][mask],"separate choices",separate)
    suite()


if __name__=='__main__':
    main()
