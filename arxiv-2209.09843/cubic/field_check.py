"""Independently check the last elimination in twinheterodox, 2612.03877v1, §3.

This checks the field-degree input, not the new cubic case.  Run with SymPy.
"""
from itertools import product
from collections import Counter
from sympy import Poly, QQ, Symbol

x = Symbol("x")
one = Poly(1,x,domain=QQ)
a = Poly(x,x,domain=QQ)
b = one-a
zero = one-one
w = a*b
choices = range(3)


def prefixes():
    # Each parameter choice gives two coefficient lists, scaled by D.
    # Entries in a list are contributions at 0,f,2f,3f.
    for i,j in product(choices, repeat=2):
        if i==j:
            continue  # Both zero undershoots, other diagonal choices overshoot.
        D = b-a+int(i==2)-int(j==2)
        assert D.degree() == 1
        U = one-a*int(i==1)-b*int(j==1)-(a+int(j==2))*(one-w)
        V = D*(one-w)-U
        A = [zero,a*D,U]
        B = [zero,b*D,V]
        yield D, [D,A[1],U,A[i]], [D,B[1],V,B[j]], A,B
    for c,i in product(range(2),choices):
        U = one-w-b*c
        A = [zero,a,U]
        V = one-U*b-w*c-A[i]
        B = [zero,b,V]
        yield one,[one,a,U,A[i]],[one,b,b*c,V],A,B


def check():
    degrees = Counter()
    factors = set()
    for D,F,G,A,B in prefixes():
        assert F[1]+G[1]==D
        assert (F[2]+G[2])*D+F[1]*G[1]==D**2
        assert (F[3]+G[3])*D+F[1]*G[2]+F[2]*G[1]==D**2
        for i,j in product(choices,repeat=2):
            f=F+[A[i]]
            g=G+[B[j]]
            eq4=(f[4]+g[4])*D+sum((f[k]*g[4-k] for k in range(1,4)),zero)-D**2
            fixed=sum((f[k]*g[5-k] for k in range(1,5)),zero)-D**2
            for p,q in product(choices,repeat=2):
                common=eq4.gcd(fixed+(A[p]+B[q])*D)
                assert not common.is_zero
                degrees[common.degree()]+=1
                for factor,_ in common.factor_list()[1]:
                    assert factor.degree()<=3
                    factors.add(factor.monic())
    assert sum(degrees.values())==972
    assert Counter(f.degree() for f in factors)=={1:8,2:6,3:2}
    assert all(f.discriminant()==592 for f in factors if f.degree()==3)
    print("972 pairs checked; distinct common irreducible factors by degree:",
          sorted(Counter(f.degree() for f in factors).items()))


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check()
