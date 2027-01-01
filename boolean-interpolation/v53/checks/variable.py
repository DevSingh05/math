"""Fixed-width certificate with variable sampling on the exterior.

The evaluation uses only rational interval arithmetic via sampling.py.
Every decimal printed in the certificate table is an exact input.
"""
import sys
from fractions import Fraction
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent))
from sampling import I, T as positive_T, log2, normal_tail, require

# weight, t, beta (zero means ordinary), v1, v2, switch, intercept, slope
rows = """
.520853901 .00198291173 0 0 0 .01 .000002104 .4368757
.116734631 .00101893114 .00548409521 0 0 .01 .000002104 .4368757
.089439231 .00062668617 0 0 .0044 .00785656962 .000002104 .9970992
.080810078 .00011378215 .00598845493 0 .0044 .00785656962 .000002104 .9970992
.025675369 .00005716367 .00648870571 .00109230788 .0055 .00786253387 -.000000988 1.1375488
.022304995 .00002553374 .00700849658 .00209627558 .0065 .00786798966 -.000004563 1.2653275
"""
s,e,c,alpha,ell = map(I,('.0078254','.0000098','.00001407','.144181795','.206884151'))
T = lambda x: I(0) if x.l == x.u == 0 else positive_T(x)
h = T(s)-c
low,high = 2*s/5,4*s/5


def div(u):
    return u*log2(u/s)+(1-u)*log2((1-u)/(1-s))


def gain(u,beta):
    return u*log2(beta/s)+(1-u)*log2((1-beta)/(1-s))


def f(u,v):
    return u-s+c+v-(T(v)+e+c)*(h-u)/(h-e)-div(u)


def endpoints(left,right,cut):
    for u,v in ((s,left),(cut,left),(cut,right),(h,right)):
        yield u,f(u,v)


def certify():
    require(0 < e.l < low.l < high.l < s.l < h.l and c.l>0 and h.u<1,'parameters')
    require(alpha.l>0 and ell.l>0 and high.l==high.u,'fixed coefficients')
    branches = []
    cuts = {e.l,s.l,high.l}
    a_sum = I(0)
    margins = []
    for row in rows.strip().splitlines():
        eta,t,beta,v1,v2,cut,a,b = map(I,row.split())
        require(eta.l>0 and e.u<t.l<high.l and t.l==t.u,'weight and exterior cut')
        require(0<=v1.l<=v1.u<=v2.l<=v2.u<=s.l and s.u<cut.l<=cut.u<h.l,'levels')
        cuts.add(t.l)
        a_sum += eta*a
        for u,val in endpoints(v1,v2,cut):
            margins.append((val-a-b*(u-s)).l)
        w = s
        if beta.l>0:
            require(0<beta.l<=beta.u<s.l,'reference probability')
            require(gain(high,beta).l>0 and gain(h,beta).l>max(v2.u,low.u)-s.l,'gain')
            w = s+gain(t,beta)
            require(w.l>s.u and w.u<Fraction('0.011'),'sampling range')
            require((div(w)/(w-s)+div(low)/(s-low)).u < 1,'entropy slopes')
            require((log2(s/beta)-log2((1-s)/(1-beta))).u < Fraction('.52'),'slope')
        g = 1+(T(v2)+e+c+T(w)-T(s))/(h-e)
        branches.append((eta,t,beta,a,b,g))
    print('Auxiliary branch minimum in billionths',float(min(margins)*10**9))
    require(min(margins)>0,'branch tests')
    margins=[]
    left,cut=I('.0034269358'),I('.0078752266')
    require(0<left.l<s.l<cut.l<h.l,'primary levels')
    for u,val in endpoints(left,s,cut):
        margins.append((alpha*val+a_sum-ell*(u-s)).l)
    print('Primary minimum in billionths',float(min(margins)*10**9))
    require(min(margins)>0,'primary tests')
    margins=[]
    for lo,hi in zip(sorted(cuts),sorted(cuts)[1:]):
        mid=(lo+hi)/2
        for p in (lo,hi):
            if p==s.l:
                continue
            u=I(p)
            result=ell*(s-u)-alpha*div(u)
            for eta,t,beta,a,b,g in branches:
                if mid<t.l:
                    term=a-g*(u-e)
                else:
                    term=b*(s-u)-div(u)
                    if beta.l>0:
                        if mid<high.l:
                            du=gain(u,beta)
                            term+=du-(T(s+du)-T(s))*(u-e)/(h-e)
                        else:
                            term-=s-u
                result+=eta*term
            margins.append(result.l)
    print('Exterior minimum away from s in billionths',float(min(margins)*10**9))
    require(min(margins)>0,'exterior tests')
    r=I(*normal_tail())
    G=s+(2*e-T(e)-c)/3
    B=s-c-T(h)
    require(0<r.l<=r.u<s.l and G.l>B.u,'entropy parameters')
    bound=(G-(s+63*r)/32)/(G-B)
    require(Fraction('.23822765316390') < bound.l<=bound.u < Fraction('.23822765316394'),'density')
    print('0.23822765316390 < sufficient threshold < 0.23822765316394')


if __name__=='__main__':
    certify()
