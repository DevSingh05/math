"""Independent interval arithmetic for the asymmetric lower bound.

Only Python's standard library is used. Each decimal arithmetic operation,
logarithm, exponential and square root is widened by one representable
decimal number on each side under round-to-nearest, ties-to-even.
"""
from decimal import Decimal as D, getcontext, ROUND_HALF_EVEN
from fractions import Fraction as F

getcontext().prec = 54
getcontext().rounding = ROUND_HALF_EVEN


def check(condition):
    if not condition:
        raise ArithmeticError('failed enclosure')


class Box:
    def __init__(self, x, y=None):
        if isinstance(x, Box):
            self.l, self.u = x.l, x.u
        else:
            self.l = D(x)
            self.u = self.l if y is None else D(y)
        check(self.l.is_finite() and self.l <= self.u and self.u.is_finite())

    def __neg__(self):
        return Box(self.u.copy_negate(), self.l.copy_negate())

    def __add__(self, x):
        x = Box(x)
        return Box((self.l+x.l).next_minus(), (self.u+x.u).next_plus())

    __radd__ = __add__

    def __sub__(self, x):
        return self+(-Box(x))

    def __rsub__(self, x):
        return Box(x)+(-self)

    def __mul__(self, x):
        x = Box(x)
        points = [a*b for a in (self.l, self.u) for b in (x.l, x.u)]
        return Box(min(points).next_minus(), max(points).next_plus())

    __rmul__ = __mul__

    def __truediv__(self, x):
        x = Box(x)
        check(x.l > 0)
        return self*Box((1/x.u).next_minus(), (1/x.l).next_plus())

    def increasing(self, f):
        return Box(f(self.l).next_minus(), f(self.u).next_plus())

    def bracket(self, lo, hi):
        check(D(lo) < self.l <= self.u < D(hi))


def rational(x):
    return Box(x.numerator)/x.denominator


def gauss():
    # arctan(1/2) + arctan(1/3) = pi/4.
    def atan(q):
        terms = [F((-1)**i, (2*i+1)*q**(2*i+1)) for i in range(81)]
        return Box(rational(sum(terms[:-1])).l, rational(sum(terms)).u)
    pi = 4*(atan(2)+atan(3))
    # For I_j = integral over [0,infinity) of x^j exp(-4x-x^2/2),
    # integration by parts gives 4I_0+I_1=1 and
    # I_j/I_(j-1) = j/(4+I_(j+1)/I_j). The zero-tail convergents
    # bracket I_0 because every map in the fraction is decreasing.
    def convergent(k):
        tail = F(0)
        for j in range(k, 0, -1):
            tail = j/(4+tail)
        return F(1)/(4+tail)
    i0 = Box(rational(convergent(241)).l, rational(convergent(240)).u)
    return i0*Box(-8).increasing(D.exp)/(2*pi).increasing(D.sqrt)


ln2 = Box(2).increasing(D.ln)


def log(x):
    return x.increasing(D.ln)/ln2


def T(x):
    return -log(2*(-x*ln2).increasing(D.exp)-1)


def proof(tag, params, cuts, values, margin, lower, upper):
    s, e, c = map(Box, params.split())
    h = T(s)-c
    cuts = [s, *map(Box, cuts.split()), h]
    levels = [*map(Box, values.split()), s]
    check(len(cuts) == 1+len(levels))
    check(0 < c.l and 0 < e.l < s.l and h.u < 1)
    check(all(a.u < b.l for a,b in zip(cuts,cuts[1:])))
    check(0 < levels[0].l and all(a.u < b.l for a,b in zip(levels,levels[1:])))
    r = gauss()
    r.bracket('0.00003167124183311992125','0.00003167124183311992126')
    check(r.u < s.l)

    def divergence(u):
        return u*log(u/s)+(1-u)*log((1-u)/(1-s))

    def J(u,v):
        cost = divergence(u)+(u-s)*divergence(e)/(s-e)
        return u-s+c+v-(T(v)+e+c)*(h-u)/(h-e)-cost

    endpoints = [J(u,v) for i,v in enumerate(levels) for u in cuts[i:i+2]]
    check(all(j.l > D(margin) for j in endpoints))
    if tag == 'v6':
        check(all((j*10**6).l > D(y) for j,y in zip(endpoints,['.139','.142','.160','.215'])))
    # Derive the mean from the individual log scores before averaging.
    g00, g01, g10, g11 = s+e, s+e-T(e), s-c, s-c-T(h)
    mean = (g00+g01+g10)/3
    check(mean.l > g11.u)
    result = (mean-(s+63*r)/32)/(mean-g11)
    result.bracket(lower,upper)
    print(tag, 'J endpoints, in billionths')
    print(' '.join(f'{(j*10**9).l:.9f}' for j in endpoints))
    print(f'{lower} < threshold < {upper}')


if __name__ == '__main__':
    proof('v6', '.007824 .0000085 .00002745', '.0078665', '.003435',
          '1.39e-7', '.23822322095821', '.23822322095822')
    proof('two levels', '.007823 .0000085225 .00002728', '.00786555', '.003434',
          '6e-9', '.23822327495561', '.23822327495563')
    proof('four levels', '.0078231 .000008533 .000027235',
          '.0078534 .00785408 .007866', '.0033 .0034475 .00355',
          '3.5e-10', '.23822329010553', '.23822329010556')

def combined():
    s,e,c,y,v0,cut1,cut2,ell,b0,b1,beta = map(Box,(
        '.0078254','.0000098','.00001451','.0044','.00342784',
        '.007875008','.007856349','1.434953','.436929','.997183','.006025'))
    low,high,h = Box('.00313016'),Box('.00626032'),T(s)-c
    options = [
        ('3.287386','.001982854',None,None,Box(0),b0),
        ('.819665','.000274676','.0025','.009491394',y,b1),
        ('.287391','.000144271','.0005','.010251032',y,b1),
        ('.133424','.000626587',None,None,y,b1)]
    def d(u):
        return u*log(u/s)+(1-u)*log((1-u)/(1-s))
    def gain(u):
        return u*log(beta/s)+(1-u)*log((1-beta)/(1-s))
    def f(u,v):
        return u-s+c+v-(T(v)+e+c)*(h-u)/(h-e)-d(u)
    a=f(s,Box(0))
    check(0<e.l<low.l<y.l<beta.l<high.l<s.l<cut2.l<cut1.l<h.l<1)
    check(0<v0.l<s.l and c.l>0 and a.l>0)
    check(gain(high).l>0 and (s+gain(h)-y).l>0)
    linear=[f(h,Box(0))-a-b0*(h-s)]
    for u,v in [(cut2,Box(0)),(cut2,y),(h,y)]:
        linear.append(f(u,v)-a-b1*(u-s))
    eta=sum(Box(o[0]) for o in options)
    interior=[f(u,v)+eta*a-ell*(u-s) for u,v in
              [(s,v0),(cut1,v0),(cut1,s),(h,s)]]
    params=[]
    pts={e.l,high.l,s.l}
    for z,t,r,w,v,b in options:
        z,t = Box(z),Box(t)
        check(z.l>0 and e.u<t.l<high.l)
        pts.add(t.l)
        if r:
            r,w=Box(r),Box(w)
            pts.add(r.l)
            check(t.u<r.l<high.l and s.u<w.l<1)
            check((d(w)/(w-s)+d(low)/(s-low)).u<1)
            check((s+gain(r)-w).l>0)
        else:
            r,w=s,s
        q=(T(w)-T(s))/(h-e)
        g=1+q+(T(v)+e+c)/(h-e)
        params.append((z,t,r,w,v,b,q,g))
    exterior=[]
    sorted_pts=sorted(pts)
    for x,x2 in zip(sorted_pts,sorted_pts[1:]):
        mid=(x+x2)/2
        for u in [Box(x),Box(x2)]:
            if u.l==s.l:
                continue
            result=ell*(s-u)-d(u)
            for z,t,r,w,v,b,q,g in params:
                if mid<t.l:
                    result+=z*(a-g*(u-e))
                else:
                    result+=z*(b*(s-u)-d(u))
                    if w.l>s.l:
                        if mid<r.l:
                            result+=z*(w-s-q*(u-e))
                        elif mid>high.l:
                            result-=z*(s-u)
            exterior.append(result)
    for name,seq in [('linear',linear),('interior',interior),('exterior',exterior)]:
        print(name,'margins in billionths', ' '.join(f'{(v*10**9).l:.6f}' for v in seq))
        check(all(v.l>0 for v in seq))
    G=s+(2*e-T(e)-c)/3
    bad=s-c-T(h)
    check(G.l>bad.u)
    bound=(G-(s+63*gauss())/32)/(G-bad)
    bound.bracket('.23822750762304','.23822750762307')
    print('.23822750762304 < threshold < .23822750762307')


if __name__=='__main__':
    combined()


def independent_rounding():
    from pathlib import Path
    import sys
    sys.path.insert(0, str(Path(__file__).resolve().parent))
    from sampling import I as Box, T as tilt, log2 as log, normal_tail
    from fractions import Fraction as D
    gauss = lambda: Box(*normal_tail())
    T = lambda u: Box(0) if u.l == u.u == 0 else tilt(u)

    s,e,c,y,v0,cut1,cut2,ell,b0,b1,beta = map(Box,(
        '.0078254','.0000098','.00001451','.0044','.00342784',
        '.007875008','.007856349','1.434953','.436929','.997183','.006025'))
    low,high,h = Box('.00313016'),Box('.00626032'),T(s)-c
    options = [
        ('3.287386','.001982854',None,None,Box(0),b0),
        ('.819665','.000274676','.0025','.009491394',y,b1),
        ('.287391','.000144271','.0005','.010251032',y,b1),
        ('.133424','.000626587',None,None,y,b1)]
    def d(u):
        return u*log(u/s)+(1-u)*log((1-u)/(1-s))
    def gain(u):
        return u*log(beta/s)+(1-u)*log((1-beta)/(1-s))
    def f(u,v):
        return u-s+c+v-(T(v)+e+c)*(h-u)/(h-e)-d(u)
    a=f(s,Box(0))
    check(0<e.l<low.l<y.l<beta.l<high.l<s.l<cut2.l<cut1.l<h.l<1)
    check(0<v0.l<s.l and c.l>0 and a.l>0)
    check(gain(high).l>0 and (s+gain(h)-y).l>0)
    linear=[f(h,Box(0))-a-b0*(h-s)]
    for u,v in [(cut2,Box(0)),(cut2,y),(h,y)]:
        linear.append(f(u,v)-a-b1*(u-s))
    eta=sum(Box(o[0]) for o in options)
    interior=[f(u,v)+eta*a-ell*(u-s) for u,v in
              [(s,v0),(cut1,v0),(cut1,s),(h,s)]]
    params=[]
    pts={e.l,high.l,s.l}
    for z,t,r,w,v,b in options:
        z,t = Box(z),Box(t)
        check(z.l>0 and e.u<t.l<high.l)
        pts.add(t.l)
        if r:
            r,w=Box(r),Box(w)
            pts.add(r.l)
            check(t.u<r.l<high.l and s.u<w.l<1)
            check((d(w)/(w-s)+d(low)/(s-low)).u<1)
            check((s+gain(r)-w).l>0)
        else:
            r,w=s,s
        q=(T(w)-T(s))/(h-e)
        g=1+q+(T(v)+e+c)/(h-e)
        params.append((z,t,r,w,v,b,q,g))
    exterior=[]
    sorted_pts=sorted(pts)
    for x,x2 in zip(sorted_pts,sorted_pts[1:]):
        mid=(x+x2)/2
        for u in [Box(x),Box(x2)]:
            if u.l==s.l:
                continue
            result=ell*(s-u)-d(u)
            for z,t,r,w,v,b,q,g in params:
                if mid<t.l:
                    result+=z*(a-g*(u-e))
                else:
                    result+=z*(b*(s-u)-d(u))
                    if w.l>s.l:
                        if mid<r.l:
                            result+=z*(w-s-q*(u-e))
                        elif mid>high.l:
                            result-=z*(s-u)
            exterior.append(result)
    for values in (linear, interior, exterior):
        check(all(x.l>D('8e-10') for x in values))
    G=s+(2*e-T(e)-c)/3
    bad=s-c-T(h)
    bound=(G-(s+63*gauss())/32)/(G-bad)
    check(D('0.23822750762304') < bound.l <= bound.u < D('0.23822750762307'))
    print('Independent rational enclosures verified the signs and final threshold.')


if __name__=='__main__':
    independent_rounding()
