"""Integer enclosures for the optimal six-piece boundary pattern.

Run with Python 3.10 or newer, without optimization. The proof explains
why the limiting boundary hexagons close and why this is a lower bound.
"""
from math import isqrt
from collections import Counter

if not __debug__:
    raise SystemExit("Assertions must be enabled.")

S = 10 ** 36

class I:
    def __init__(self, a, b=None):
        if isinstance(a, I):
            self.l, self.h = a.l, a.h
        else:
            self.l, self.h = a, a if b is None else b
        assert self.l <= self.h

    def __neg__(self):
        return I(-self.h, -self.l)

    def __add__(self, x):
        x = val(x)
        return I(self.l+x.l, self.h+x.h)

    __radd__ = __add__

    def __sub__(self, x):
        return self + (-x)

    def __rsub__(self, x):
        return -self + x

    def __mul__(self, x):
        x = val(x)
        products = [a*b for a in (self.l,self.h) for b in (x.l,x.h)]
        return I(min(products)//S, -(-max(products)//S))

    __rmul__ = __mul__

    def __truediv__(self, x):
        x = val(x)
        assert x.l > 0
        return self * I(S*S//x.h, -(-S*S//x.l))

    def __rtruediv__(self, x):
        return val(x) / self

    def __lt__(self, x):
        return self.h < val(x).l

    def __gt__(self, x):
        return self.l > val(x).h

def val(x):
    if isinstance(x, I):
        return x
    assert type(x) is int
    return I(S*x)

def sqrt(x):
    x = val(x)
    return I(isqrt(x.l*S), isqrt(x.h*S)+1)

def dec(s):
    a,b = s.split('.')
    assert len(b) <= 36 and a.isdigit() and b.isdigit()
    return I(int(a+b.ljust(36,'0')))

def bounds(a,b):
    return I(dec(a).l, dec(b).h)

def sq(x):
    return x*x

def f(x):
    return sqrt(1-1/sq(x))

def G(R,d):
    return f(R-d)+f(R+d)-1

def F(R,d,u,v):
    y = sqrt(sq(R)-sq((u+v)/2))
    return sq((u-v)/2)+sq(1-y)-sq(d)

def isolate():
    low = dec('1.29832127879608')
    high = dec('1.29832127879609')
    R = I(low.l,high.h)
    d = bounds('0.27093848750490','0.27093848750493')
    t = bounds('0.87981248844470','0.87981248844490')
    assert G(R,I(d.l)) > 0 > G(R,I(d.h))
    assert F(R,d,1/I(t.l),1) > 0 > F(R,d,1/I(t.h),1)
    for r,dd,tt,sg in [
        (low, '0.27093848750490929478', '0.87981248844480235748', 1),
        (high,'0.27093848750492111709', '0.87981248844477534113',-1),
    ]:
        l = dec(dd)
        h = l+dec('0.00000000000000000001')
        assert G(r,l) > 0 > G(r,h)
        z = dec(tt)
        tl = z-dec('0.00000000000000000010')
        th = z+dec('0.00000000000000000010')
        assert F(r,I(l.l,h.h),1/tl,1) > 0 > F(r,I(l.l,h.h),1/th,1)
        assert sg*F(r,I(l.l,h.h),1/(sqrt(2)*r-1),I(tl.l,th.h)) > 0
    p = sqrt(2)*R-1
    for u,v in [(1/p,t),(1/t,val(1))]:
        s = (u+v)/2
        y = sqrt(sq(R)-sq(s))
        assert 0 < y < 1
        assert s/y > u and s/y > v
        assert y/s > dec('0.6')
        assert 0 < (u-v)*y/(2*s*(1-y)) < 1
    assert R < dec('1.299')
    assert 1/p > 1/t > dec('1.13')
    assert t < 1 and p < 1
    return R,p,t

def sub(a,b):
    return (a[0]-b[0],a[1]-b[1])

def dot(a,b):
    return a[0]*b[0]+a[1]*b[1]

def cross(a,b):
    return a[0]*b[1]-a[1]*b[0]

def hexagon(R,u,v):
    s = (u+v)/2
    O = (s,sqrt(sq(R)-sq(s)))
    A = (u,val(1))
    n = (val(0),val(-1))
    vertices = [(val(0),val(0)),(u+v,val(0))]
    for _ in range(4):
        w = vertices[-1]
        z = sub(w,A)
        n = tuple(2*z[j]/dot(z,z)-n[j] for j in range(2))
        direction = (-n[1],n[0])
        length = -2*dot(sub(w,O),direction)
        assert length > 0
        vertices.append(tuple(w[j]+length*direction[j] for j in range(2)))
    def edge(i,j):
        e = sub(vertices[i],vertices[j])
        return sqrt(dot(e,e))
    return vertices,edge(0,5),edge(1,2)

def boundary():
    R,p,t = isolate()
    B,bl,br = hexagon(R,1/p,t)
    C,cl,cr = hexagon(R,1/t,val(1))
    L = 1+p
    a = L*(2*p-1+sq(p))/(1+sq(p))
    k = a/bl
    h = k*br/cl
    r = 1/(L+k*(1/p+t)+h*(1/t+1))
    assert r > 0 and a > 0 and h > 0
    def move(v,b,r):
        return (b-r*v[0],1-r*v[1])
    Q = {1:(val(1),val(1)),9:(val(0),val(1))}
    for i,w in zip([0,5,4,3,6,2],B):
        Q[i] = move(w,1-L*r,r*k)
    for i,w in zip([5,9,8,7,10,4],C):
        point = move(w,Q[5][0],r*h)
        if i not in Q:
            Q[i] = point
    corner = (1-r,1-r)
    diagonal = sub(Q[2][::-1],Q[2])
    assert cross(diagonal,sub(corner,Q[2])) > r*sqrt(dot(diagonal,diagonal))
    # The last common edge is perpendicular to the square side.
    Q[8] = (val(0), Q[8][1])
    return Q

INTERIOR = {
    11: (236979, 637146),
    12: (262186, 569397),
    13: (351125, 559805),
    14: (44624, 703119),
    15: (81317, 669297),
    16: (131642, 682154),
    17: (0, 680927),
    18: (169870, 637702),
    19: (364972, 440614),
    20: (64743, 612963),
    21: (0, 625975),
    22: (131248, 573334),
    23: (201014, 512218),
    24: (246460, 412214),
    25: (246500, 246500),
    26: (0, 0),
}
DISKS = {
    2: (511481, 511481, 521749, 521749, 152940),
    3: (207980, 705281, 212781, 713271, 67553),
    4: (308367, 624982, 313386, 627011, 59915),
    6: (0, 744753, 0, 750988, 56863),
    7: (92504, 713612, 94060, 717238, 39965),
    8: (199854, 584088, 199099, 580410, 53030),
    9: (286974, 495125, 289928, 492296, 70830),
    10: (38091, 657329, 39440, 654639, 37900),
    11: (116199, 633136, 118638, 627790, 43451),
    12: (338045, 338045, 329377, 329377, 91109),
    13: (0, 351276, 0, 310501, 245232),
}
# w exchanges coordinates and r changes the sign of the first.
FACES = [
    "0 2 w2 w0 1",
    "0 5 4 3 6 2",
    "w2 2 6 13 19 w19 w13 w6",
    "3 4 10 16 18 11",
    "3 11 12 13 6",
    "4 5 9 8 7 10",
    "r7 r14 17 14 7 8",
    "7 14 15 16 10",
    "11 18 22 23 12",
    "12 23 24 19 13",
    "14 17 21 20 15",
    "15 20 22 18 16",
    "w19 19 24 25 w24",
    "20 21 r20 r22 r23 r24 r25 26 25 24 23 22",
]

def micro(v):
    return tuple(val(x)/1000000 for x in v)

def check():
    assert len(FACES)==14 and set(DISKS)==set(range(14))-{0,1,5}
    assert set(INTERIOR)==set(range(11,27))
    assert FACES[0]=="0 2 w2 w0 1"
    assert FACES[1]=="0 5 4 3 6 2"
    assert FACES[5]=="4 5 9 8 7 10"
    Q = boundary()
    assert set(Q)==set(range(11))
    Q.update({i:micro(v) for i,v in INTERIOR.items()})
    def key(x):
        return (x.l,x.h)
    def pkey(point):
        return tuple(map(key,point))
    def read(s):
        x,y = Q[int(s.lstrip('wr'))]
        if s.startswith('w'):
            return y,x
        if s.startswith('r'):
            return -x,y
        return x,y
    # Each orbit has one representative 0 <= x <= y <= 1.
    # The y axis and the diagonal are the only stabilizers besides
    # the origin, whose orbit has size one.
    for i,(x,y) in Q.items():
        if i in (8,9,17,21,26):
            assert x.l==x.h==0
        else:
            assert x > 0
        if i in (1,25,26):
            assert key(x)==key(y) and x.l==x.h
        else:
            assert x < y
        for j,(u,v) in Q.items():
            if j<i:
                assert x<u or u<x or y<v or v<y
    seen = set()
    edges = Counter()
    for i,face in enumerate(FACES):
        earlier = len(seen)
        points = list(map(read,face.split()))
        m = len(points)
        for j,a in enumerate(points):
            b = points[(j+1)%m]
            e = sub(b,a)
            for h in range(2,m):
                assert cross(e,sub(points[(j+h)%m],a)) > 0
            if i in DISKS:
                X,Y,U,V,r = micro(DISKS[i])
                assert r > 0
                assert cross(e,sub((X,Y),a)) > r*sqrt(dot(e,e))
                w = sub((U,V),a)
                assert dot(w,w) < sq(dec('1.29')*r)
        for d in [1,-1]:
            for sx in [-1,1]:
                for sy in [-1,1]:
                    poly = [pkey((sx*a[::d][0],sy*a[::d][1])) for a in points]
                    if sx*sy*d < 0:
                        poly.reverse()
                    start = poly.index(min(poly))
                    poly = tuple(poly[start:]+poly[:start])
                    if poly in seen:
                        continue
                    seen.add(poly)
                    edges.update(zip(poly,poly[1:]+poly[:1]))
        assert len(seen)>earlier
    assert len(seen)==92
    assert all(x==1 for x in edges.values())
    assert len({a for a,b in edges})==185
    top = list(map(read,"1 0 5 9 r5 r0 r1".split()))
    assert all(a[1].l==a[1].h==S for a in top)
    assert all(a[0] > b[0] for a,b in zip(top,top[1:]))
    boundary_edges = Counter()
    for _ in range(4):
        row = list(map(pkey,top))
        boundary_edges.update(zip(row,row[1:]))
        top = [(-y,x) for x,y in top]
    assert Counter({(a,b):n for (a,b),n in edges.items()
                    if (b,a) not in edges}) == boundary_edges
    assert (len(edges)+len(boundary_edges))//2==276
    print("Root isolated in (1.29832127879608, 1.29832127879609).")
    print("92 faces, 185 vertices, 276 edges. Interior ratios below 1.29.")

if __name__ == '__main__':
    check()
