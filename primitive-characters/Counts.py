"""Finite, exact diagnostics. The representation arguments are analytic."""
from collections import Counter
from fractions import Fraction as Q
from itertools import permutations, product
from math import factorial

def orders_of_permutations(n):
    orders = Counter()
    for x in permutations(range(n)):
        y = x
        o = 1
        while y != tuple(range(n)):
            y = tuple(x[i] for i in y)
            o += 1
        orders[o] += 1
    return orders

def psl27_orders():
    # determinant-one 2 by 2 matrices modulo simultaneous sign.
    def canonical(x):
        return min(x, tuple((-i) % 7 for i in x))
    def mul(x,y):
        a,b,c,d = x
        e,f,g,h = y
        return canonical(tuple(i % 7 for i in (a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h)))
    group = {canonical((a,b,c,d)) for a,b,c,d in product(range(7),repeat=4) if (a*d-b*c) % 7 == 1}
    I = (1,0,0,1)
    assert len(group)==168
    counts = Counter()
    classes = set()
    for x in group:
        y = x
        k = 1
        while y!=I:
            y=mul(x,y)
            k+=1
            assert k<=168
        counts[k]+=1
        if k==7:
            classes.add(frozenset(mul(mul(g,x),canonical((g[3],-g[1],-g[2],g[0]))) for g in group))
    assert sorted(map(len,classes)) == [24,24]
    assert counts=={1:1,2:21,3:56,4:42,7:48}
    assert Q(counts[7],len(group)) == Q(2,7)
    assert Q(len(group)-counts[3],2*len(group)) == Q(1,3)
    print("PSL(2,7)", sorted(counts.items()), "order-seven classes",sorted(map(len,classes)))

if __name__=="__main__":
    psl27_orders()
    S4 = orders_of_permutations(4)
    assert Q(24-S4[2],24) == Q(5,8)
    print("Cube rotations",sorted(S4.items()))
    for n in [5,6,8]:
        even = [p for p in permutations(range(n)) if sum(p[i]>p[j] for i in range(n) for j in range(i+1,n))%2==0]
        assert 2*len(even)==factorial(n)
        fixed = Counter(sum(p[i]==i for i in range(n)) for p in even)
        if n==5:
            assert Q(fixed[2],len(even))==Q(1,3)
        else:
            f0=sum(Q((-1)**i,factorial(i)) for i in range(n))+Q(n-2,factorial(n-1))
            assert Q(fixed[1],len(even))==f0 and f0>=Q(1,3)
        print("A",n,"fixed points and frequencies",sorted(fixed.items()))
