#!/usr/bin/env python3
"""Finite stress tests of several separate steps. Not a formal proof."""
from itertools import product
from math import gcd
from verify import sigma, exact, legal_pairs

def column_checks():
    # Left and right columns and the two sign projections.
    X = lambda x: 1 if x in "ad" else -1
    Y = lambda x: 1 if x in "acf" else -1
    for c,(l,r) in sigma.items():
        assert (X(l),Y(l)) == (X(c),X(c))
        assert (X(r),Y(r)) == (Y(c),-X(c))
    for s, letters in (("00","ab"),("001","cd"),("011","ab"),("0010","ae")):
        A = set(sigma)
        for digit in s:
            A = {sigma[x][int(digit)] for x in A}
        assert A == set(letters)
    print("Sign recurrences and residue images passed.")

def blocks(c, k):
    s = c
    for _ in range(k):
        s = "".join(sigma[a] for a in s)
    return s

def direct(d, size_power=12):
    # Materialize the two blocks. No compressed summaries.
    size = 1 << size_power
    best = 0
    for pair in legal_pairs("a"):
        w = blocks(pair, size_power)
        for r in range(d):
            last, run = None, 0
            for x in w[r::d]:
                run = run+1 if last == x else 1
                best = max(best,run)
                last = x
    assert best*d <= size
    return best

def local_checks():
    X = lambda x: 1 if x in "ad" else -1
    Y = lambda x: 1 if x in "acf" else -1
    words = [blocks(s,6) for s in legal_pairs('a')]
    def factors(proj, length, mod):
        return [{tuple(map(proj,w[i:i+length])) for w in words
                 for i in range(j,64,mod)} for j in range(mod)]
    U = factors(X,11,4)
    assert all(U[i].isdisjoint(U[j]) for i in range(4) for j in range(i))
    assert factors(X,9,1)[0].isdisjoint(factors(Y,9,1)[0])
    A,B = factors(lambda x:(X(x),Y(x)),33,2)
    assert all(any(x == -u and y == -v for (x,y),(u,v) in zip(a,b))
               for a in A for b in B)
    print("All local factor exclusions passed for both fixed points.")
    for d in range(1,67):
        assert direct(d) == exact(d)[0]
    print("Materialized block checks agree with the summary algorithm for d=1..66.")

def min_image(cols,n):
    levels = [{frozenset(range(n))}]
    visited = set(levels[0])
    while True:
        nxt = {frozenset(T[s] for s in S) for S in levels[-1] for T in cols} - visited
        if not nxt:
            break
        visited.update(nxt)
        levels.append(nxt)
    rank, u, S = min((len(S),i,tuple(sorted(S))) for i,row in enumerate(levels)
                     for S in row)
    return rank,u,S

def check_lemma(cols,n,m,mu,s,S,u):
    # Enumerate actual endpoint sets by unconstrained digit recursion.
    q = len(cols)
    log, power = 0, 1
    while power < m:
        power *= q
        log += 1
    bound = (mu+1)*log+(2*mu+1)*u+mu
    sets = [set() for _ in range(m)]
    sets[0].add(s)
    for _ in range(bound+1):
        if all(len(A.intersection(S)) > mu for A in sets):
            return
        for g in range(1,len(S)+1):
            if m % g == 0 and set(S).intersection(*sets[::g]):
                return
        new = [set() for _ in range(m)]
        for x,A in enumerate(sets):
            for a,T in enumerate(cols):
                new[(q*x+a)%m].update(T[t] for t in A)
        sets = new
    raise AssertionError((cols,n,m,mu,s,S,u))

def lemma_checks():
    cases, systems = 0, 0
    for n,q in ((2,2),(3,2),(2,3),(2,4)):
        for cols in product(product(range(n),repeat=n),repeat=q):
            systems += 1
            r,u,S = min_image(cols,n)
            for m in range(1,20):
                if gcd(q,m) != 1:
                    continue
                for mu,s in product(range(1,r+1),S):
                    check_lemma(cols,n,m,mu,s,S,u)
                    cases += 1
    print("Residue lemma passed for",cases,"parameter choices across",
          systems,"transition tables.")

if __name__ == "__main__":
    column_checks()
    local_checks()
    lemma_checks()

