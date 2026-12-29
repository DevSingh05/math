"""Finite local consistency and exact endpoint tests. Ordinary Python 3."""
if not __debug__: raise SystemExit("Enable assertions for these checks.")
from itertools import product

def mul(x,y):
    return 0 if not x or not y else 1+(x+y-2)%3

def sq(x):
    return mul(x,x)

def tr(x):
    return x ^ sq(x)

def pair(x,y):
    return tr(mul(sq(x),y))

K=range(4)
def local():
    count=0
    for a,b in product(K,repeat=2):
        def H(x):
            return mul(a,x)^mul(b,sq(x))
        trace=(H(1)&1)^(H(2)>>1)
        assert trace==tr(a)
        if trace:
            assert bool(b)==any(H(x)==0 for x in K if x)
        else:
            assert (b==0)==(all(H(x)==0 for x in K) or all(H(x)==x for x in K))
        for eps in [0,1]:
            def M(x):
                return H(x)^mul(eps,x)
            for y in K:
                assert mul(2,M(y))^M(mul(2,y))==mul(b,sq(y))
            for x,y in product(K,repeat=2):
                assert pair(x,M(y))^pair(M(x),y)^trace*pair(x,y)==0
                if b:
                    z,w=mul(b,sq(x)),mul(b,sq(y))
                    assert pair(z,y)==tr(mul(mul(z,w),sq(b)))
                    assert pair(x,mul(2,M(y)))^pair(M(x),mul(2,y))^trace*pair(x,mul(2,y))==pair(z,y)
                count+=1
    print('Local ordered graph vectors incl. both trace parities',count)
def endpoint():
    cases=0
    for c in range(13):
        for ell in range(3):
            if not ell and c==0: continue
            for n in range(51):
                for t in range(1,n+1):
                    typ=ell; cap=c; inc=0
                    for _ in range(t):
                        if typ==0:
                            assert cap>0
                            cap-=1
                            inc+=2
                            if cap==0: typ=1
                        else:
                            inc+=2-2*typ
                            cap+=1
                            typ=0
                    inc+=2*(n-t)
                    assert inc==2*n-2*max(ell,(t-c+1)//2+(ell==2))
                    cases+=1
    print('Endpoint transitions',cases)
if __name__=='__main__':
    local()
    endpoint()

def intervals():
    """Numerical paths from the proof of Theorem 5, including both parities."""
    total = 0
    for s,n in product(range(17),range(17)):
        for r0 in range(min(2,s)+1):
            drops = min(n,(s-r0)//2)
            attainable = {s+2*i for i in range(-drops,n+1)}
            assert attainable == {q for q in range(s-2*n,s+2*n+1,2) if q >= r0}
            total += 1
        for t,c,ell in product(range(1,n+1),range(10),range(3)):
            # Only necessary restrictions on the formal initial data.
            if (not ell and not c) or s < ell:
                continue
            # Positive number of drops, followed by preserving the space.
            attained = {s-2*i for i in range(1,min(n,s//2)+1)}
            # Follow the maximizing path and consider stopping at each step.
            q, cap, typ = s,c,ell
            for i in range(n+1):
                if typ != 2 or i >= t:
                    attained.add(q)
                if i == n:
                    break
                if i >= t:
                    q += 2
                elif typ:
                    q += 2-2*typ
                    cap += 1
                    typ = 0
                else:
                    assert cap > 0
                    cap -= 1
                    q += 2
                    typ = int(cap == 0)
                assert q >= 0
            top = s+2*n-2*max(ell,(t-c+1)//2+int(ell==2))
            assert attained == {q for q in range(s-2*n,top+1,2) if q >= 0}
            total += 1
    print('Full interval path tests',total)

if __name__ == '__main__':
    intervals()
