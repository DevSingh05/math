"""Exact checks of the six-index example and of the weighted splitting estimate."""
from fractions import Fraction
from itertools import combinations
from math import gcd

indices = (43,54,48,55,44,53)
edges = {(d,e,k): gcd(d+k,e+k) for d,e in combinations(indices,2)
         for k in (0,1) if gcd(d+k,e+k)>=6}
assert list(edges.values())==[11,6,7,11,9]
assert tuple(edges)==tuple((d,e,1-i%2) for i,(d,e) in enumerate(zip(indices,indices[1:])))

def plays(active,chosen):
    if not active:
        assert all(not (chosen[d]==chosen[e]==k) for d,e,k in edges)
        return 1
    legal = [(d,k) for d in active for k in (0,1)
             if not any(d in (a,b) and a in active and b in active and c==k for a,b,c in edges)]
    assert legal
    return sum(plays(active-{d}, {**chosen,d:k}) for d,k in legal)

def val(n,p):
    a=0
    while not n%p:
        a+=1
        n//=p
    return a

def phi(n):
    return sum(gcd(n,i)==1 for i in range(n))

def tests():
    count=0
    for base in (6,10,30,42):
        # Every leaf is a different cofactor for the same reduced denominator.
        cfs=(6,8,9,10,12,14,15,18,21,25)
        primes=(2,3,5,7)
        def diff(a,b):
            return max(p for p in primes if val(a,p)!=val(b,p))
        weights={r:Fraction(phi(base),base*r) for r in cfs}
        def tree(block,gaps):
            if len(block)==1:
                return weights[block[0]]
            p=max(diff(a,b) for a,b in combinations(block,2))
            parts={}
            for a in block:
                parts.setdefault(val(a,p),[]).append(a)
            return (sum if p in gaps else max)(tree(v,gaps) for v in parts.values())
        # Pick the four possible single gaps, without gaps, and all gaps.
        laws=[[(set(),Fraction(1,2)),(set(primes),Fraction(1,2))],
              [({p},Fraction(1,4)) for p in primes],
              [(set(),Fraction(9,10))]+[({p},Fraction(1,40)) for p in primes]]
        answers={}
        for gaps in [set(),set(primes)]+[{p} for p in primes]:
            best=Fraction(0)
            for mask in range(1<<len(cfs)):
                selected=[r for j,r in enumerate(cfs) if mask>>j&1]
                if all(diff(a,b) in gaps for a,b in combinations(selected,2)):
                    best=max(best,sum(weights[r] for r in selected))
                count+=1
            assert tree(cfs,gaps)==best
            answers[frozenset(gaps)]=best
        for law in laws:
            delta=max(sum(prob for g,prob in law if p in g) for p in primes)
            avg=sum(prob*answers[frozenset(g)] for g,prob in law)
            assert avg<=max(weights.values())+delta*(sum(weights.values())-max(weights.values()))
    print(count,"subsets checked against the valuation tree. All weighted bounds passed.")

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    print("Path edge denominators",list(edges.values()))
    print(plays(set(indices),{}),"complete legal plays checked.")
    tests()
