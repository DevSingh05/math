"""Exact arithmetic checks for the two weight gaps. Python 3.10+."""
from itertools import combinations_with_replacement as pairs
from collections import Counter


def bands(D):
    return [(2*D+2, 5*D//2-10), (5*D//2+2, 11*D//4-18)]


def check(c):
    q = 1 << (c-1)
    def allowed(a):
        if a < q or a % 2:
            return False
        if a < 2*q:
            return (2*q-a).bit_count() == 1
        return a % 4 == 0 or all(not (lo <= a <= hi) for lo, hi in bands(q))
    low = [2*q-(1 << j) for j in range(c-1,0,-1)]
    for x,y in pairs([0]+[1<<i for i in range(c+1)],2):
        for e in (0,1):
            if e and x == 0:
                continue
            W = 6*q-2*(1+x+y-2*e)
            lo,hi = bands(2*q)[1]
            if lo <= W <= hi and W % 4 == 2:
                assert y == q//4 and x >= 8
                assert x*y > 2*q or (x*y == 2*q and e == 0)
    counts = Counter()
    for band,(lo,hi) in enumerate(bands(2*q)):
        assert (hi-lo)%4 == 0 and hi%4 == 2
        if band:
            assert 4*q+5*q//2-6-hi > q
            assert hi-21*q//4 < q//4
        for W in range(lo,hi+1,4):
            counts['candidate weights'] += 1
            delta = W-5*q
            if band:
                assert 2*(bands(q)[1][1]+4)-W >= -10
                assert (W-11*delta)*(1<<(2*c)) > W**2+10*W
                assert (q-delta)//2-1 >= q//4+8
                assert delta+6 < q//2
            for x in low[1:]:
                if 3*x>W:
                    break
                for y in low[1:]:
                    if 2*y>W-x:
                        break
                    if y<x:
                        continue
                    z=W-x-y
                    if allowed(z):
                        counts['triples needing exterior algebra'] += 1
                        assert band and x==3*q//2 and 7*q//4<=y<=2*q-16 and z==2*q-2
            R=W-q
            assert R<2*q+5*q//2-6
            ab={(a,R-a) for a in low if a%4==0 and allowed(R-a)}
            if allowed(R-(2*q-2)):
                ab.add((R-(2*q-2),2*q-2))
            assert all(a%4==0 and b%4==2 for a,b in ab)
            coeff={b-a for a,b in ab}
            if any(b==2*q-2 for a,b in ab):
                counts['small section tests'] += 1
                assert {(x+y)//2 for x,y in pairs(coeff,2)} & {2,-2,q-2,2-q} <= {q-2}
                if not band:
                    assert 2*q < W-2*(q-1) < 3*q
            deltas={2*q-a for a,b in ab if b!=2*q-2}
            if not band:
                assert deltas <= {q}
                continue
            assert all(z>=16 and z.bit_count()==1 for z in deltas)
            small=[z for z in deltas if z<q//4]
            if small:
                counts['graph branch tests'] += 1
                u=min(small)
                e=q//2-u-delta
                assert e in (2,6) and deltas <= {u,q//2,q}
                assert q//2-u not in (0,u,q-u)
                assert q//8+7*u//8 > (q-delta-2)//4
                for h in range(1,c+1):
                    if (q-u)%(1<<h)==0 and 4*(u+(q-u)//(1<<h)) <= q-delta-2:
                        assert 4<=h<=c-4
                        assert 3*q+delta+2*(1<<h)<4*q-(4*q>>h)
    assert counts['candidate weights'] == q//4-2 + max(0,q//8-4)
    return counts


def endpoint(c):
    # Coordinate blocks U,V,W,Z have sizes c-3,3,3,c-3.
    D = 1<<c
    U = (1<<(c-3))-1
    V = 7<<(c-3)
    W = 7<<c
    Z = U<<(c+3)
    def points(mask):
        x=mask
        while x:
            yield x
            x=(x-1)&mask
        yield 0
    a,b,d=(set(points(mask)) for mask in (U|V,U|W,V|Z))
    assert len(a)==len(b)==len(d)==D
    assert (len(a&b),len(a&d),len(b&d),len(a&b&d))==(D//8,8,1,1)
    support=a^b^d
    assert len(support)==11*D//4-14
    signed={x:(1-2*(x.bit_count()%2))*(int(x in a)-int(x in b)-int(x in d))
            for x in a|b|d}
    assert {x for x,v in signed.items() if v}==support
    assert set(signed.values())<={-1,0,1}
    assert sum(signed.values())==0 and len(support)//2==11*(1<<(c-3))-7
    if c<=9:
        # Integer superset sums are all the balance equations of a [c-1]-trade.
        sums=[signed.get(x,0) for x in range(1<<(2*c))]
        for i in range(2*c):
            step=1<<i
            for first in range(0,len(sums),2*step):
                for j in range(first,first+step):
                    sums[j]+=sums[j+step]
        assert all(not v for x,v in enumerate(sums) if x.bit_count()<c)
        # Truth table to squarefree coefficients by inversion on the cube.
        v=bytearray(1<<(2*c))
        for x in support:
            v[x]=1
        for i in range(2*c):
            step=1<<i
            for first in range(step,len(v),2*step):
                for j in range(first,first+step):
                    v[j]^=v[j-step]
        assert max(j.bit_count() for j,x in enumerate(v) if x)==c
    return len(support)


if __name__=='__main__':
    total=Counter()
    for c in range(5,19):
        total.update(check(c))
        if c<7: continue
        print('c',c,'upper interval',bands(1<<c)[1],'attained',endpoint(c))
    print(dict(total))

