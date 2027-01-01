"""Check the witness and activation steps for three lists, every order.

The only raw information needed by the order argument is which counts are
available at the lower and upper vectors. Allow all pairs of availability
sets and all compatible slices. Test every ordered partition of the indices.
"""
from itertools import product
from functools import cache
from collections import Counter

if not __debug__:
    raise RuntimeError("Enable assertions.")

def below(a):
    b=a
    while True:
        yield b
        if not b:
            return
        b=(b-1)&a

@cache
def upsets(a):
    sets=[]
    for s in below(sum(1<<i for i in below(a) if i)):
        if all(not (s>>i)&1 or all((s>>(i|j))&1 for j in below(a^i)) for i in below(a)):
            sets.append(frozenset(i for i in below(a) if (s>>i)&1))
    return sets

@cache
def admissible(g,h):
    return [(A,B) for A in upsets(g) for B in upsets(h) if A<=B]

totals=Counter()
for assignment in product(range(3),repeat=3):
    levels=max(assignment)+1
    if set(assignment)!=set(range(levels)):
        continue
    totals['partitions']+=1
    # masks through successive levels
    m=[sum(1<<x for x,a in enumerate(assignment) if a<j) for j in range(levels+1)]
    for h in below(7):
        for g in below(h):
            for A,B in admissible(g,h):
                # A is the lower slice, B the upper one.
                for J in below(h):
                    K=h^J
                    for e in B:
                        c=[(e&mask)|(J&~mask) for mask in m]
                        t=next(i for i,z in enumerate(c) if z in B)
                        U={f for f in A if not f&~c[t]}
                        if not U:
                            continue
                        totals['changed_pairs']+=1
                        if not t:
                            assert g&J in U
                            totals['root']+=1
                            continue
                        totals['nonroot']+=1
                        D=[{0}]
                        for i in range(1,levels+1):
                            new=m[i]^m[i-1]
                            exts=set()
                            for z in D[-1]:
                                for x in below(g&new):
                                    cand=z|x
                                    if i<t:
                                        ok=all(((cand&m[a])|(J&~m[a])) not in B for a in range(i+1))
                                    else:
                                        ok=not (x&K)
                                    if ok:
                                        exts.add(cand)
                                    else:
                                        assert x&K
                            D.append(exts)
                        assert D[-1].isdisjoint(A)
                        C={f&m[t] for f in U}
                        for a in C:
                            assert (a&m[t-1]) in D[t-1]
                            assert a&K&(m[t]^m[t-1])
                            assert (a|(J&g&~m[t])) in U
                            totals['prefix']+=1
                            if (a&K&(m[t]^m[t-1])).bit_count()>1:
                                totals['multiple_new_hits']+=1
                for f in A:
                    for t,mask in enumerate(m):
                        req=f&mask
                        I=f&~mask
                        for z in below(h):
                            if not z or z in B or z&req!=req:
                                continue
                            assert I&~z
                            a=req or (z&-z)
                            assert a and a not in B
                            assert not req or not (a&~g)
                            assert not (a&~(g|(z&-z)))
                            totals['missing_activation']+=1
print(totals)
