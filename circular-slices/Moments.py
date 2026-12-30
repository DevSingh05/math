"""Independent symbolic and finite checks of the odd-cardinality extremizers."""
from functools import lru_cache
from itertools import combinations_with_replacement
from math import isqrt
from fractions import Fraction as Q
import sympy as sym


def identities():
    k,r,s,u=sym.symbols("k r s u")
    a=1-r*r
    X=-(a+s)/2
    Y=sym.symbols("Y")
    i=sym.I
    v=X+i*Y
    t=X-i*Y
    def z(w):
        return 1+k/2*((w/k+i*sym.sqrt(1-s/k**2)*w/sym.sqrt(s))**2
                        +(w/k-i*sym.sqrt(1-s/k**2)*w/sym.sqrt(s))**2)
    def normexpr(f):
        return sym.cancel(sym.expand(f(v)*f(t)).subs(Y**4,(s-X**2)**2).subs(Y**2,s-X**2))
    P=normexpr(z)
    E=normexpr(lambda w: ((1+w)**2-z(w))/2)
    H=(k+(1-2/k)*s)/2
    assert sym.cancel(P-((k+1-2*s/k)**2-(k-2*s/k)*(a+s)**2/s))==0
    assert sym.cancel(E-(s+H**2-(a+s)*H))==0
    assert sym.cancel(sym.diff(E,s)+(1-2/k)*(a+(1+2/k)*s)/2)==0
    D=sym.diff(P,s)
    assert sym.cancel(D-(k*a**2/s**2-(k+4+4*r**2/k)+4*(k+2)*s/k**2))==0
    L=(1-r)**2
    assert sym.cancel(k**2*L*D.subs(s,L)-4*(k+1-r)*(k*(k+1)*r-k+2*(1-r)**3))==0
    assert sym.cancel(E.subs(s,L)-((k-1+r**2)/2-L/k)**2)==0
    assert sym.cancel(P.subs(s,L)-(k-1-2*L/k)**2)==0
    A=normexpr(lambda w:z(w)-u*(1+w)**2)
    assert sym.cancel(A-((1-u)*P+4*u*E-u*(1-u)*r**4))==0
    print("Symbolic identities verified.")


@lru_cache(None)
def bounds(n,r):
    k=n-1
    a=1-r*r
    L=(1-r)**2
    U=(1+r)**2
    def deriv(s):
        return 4*(k+2)*s**3-(k**3+4*k*k+4*k*r*r)*s*s+k**3*a*a
    def val(s):
        return (k+1-2*s/k)**2-(k-2*s/k)*(a+s)**2/s
    assert deriv(U)<0
    if deriv(L)<=0:
        b=L
    else:
        low=L
        high=U
        for _ in range(48):
            b=(low+high)/2
            if deriv(b)>0:low=b
            else:high=b
    assert L<=b<=U
    # Any feasible b gives a lower witness for the proposed envelope.
    return val(b),((k-1+r*r)/2-L/k)**2


def grid(n,d):
    pts=[(x,y,x*x-y*y,2*x*y) for x in range(-d,d+1) for y in range(-d,d+1)
         if x*x+y*y==d*d]
    tested=inside=exact=peq=eeq=0
    for sample in combinations_with_replacement(pts,n):
        tested+=1
        x,y,h,l=map(sum,zip(*sample))
        sq=x*x+y*y
        if sq>=d*d:continue
        inside+=1
        c=isqrt(sq)
        if c*c!=sq:continue
        exact+=1
        p=Q(h*h+l*l,d**4)
        e=Q((x*x-y*y-h)**2+(2*x*y-l)**2,4*d**4)
        pp,ee=bounds(n,Q(c,d))
        assert p<=pp and e<=ee, (n,d,sample,pp,ee)
        peq+=int(p==pp)
        eeq+=int(e==ee)
    print(f"n={n}, denominator={d}, directions={len(pts)}. Tuples={tested}, r<1={inside}, rational r checked={exact}, p2 equalities={peq}, e2 equalities={eeq}")


if __name__=='__main__':
    identities()
    for n,d in [(5,25),(7,25),(9,5)]:grid(n,d)
