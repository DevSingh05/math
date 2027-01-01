"""Rational interval certificate for the contracted rank comparison."""
import sys
from fractions import Fraction as Q
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from sampling import I,T as positive_T,log2,normal_tail,require

s,e,c=map(I,('.007828','.00001227','.00001234'))
l,w,k,eta,xi,z,b,v,r=map(I,('.501','1.817','.505','.72','.0945','1.009','1.61','.673','.678'))
T=lambda x:I(0) if x.l==x.u==0 else positive_T(x)
t=lambda x:T(s*x)/s
E=e/s
C=c/s
H=t(1)-C
def div(a):
    x=s*a
    y=0 if x.u==x.l==0 else x*log2(a)
    return (y+(1-x)*log2((1-x)/(1-s)))/s
def f(a,y):
    return a-1+C+y-(t(y)+C+E)*(H-a)/(H-E)-div(a)
def certify():
    require(0<E.l<E.u<l.l<k.l<1<z.l<b.l<H.l,'cuts and fields')
    require(0<r.l<1 and 0<l.l<v.l<1<w.l<H.l and (s*H).u<1,'sampling ranges')
    require(s.l>0 and c.l>0 and e.l>0 and eta.l>0 and xi.l>0,'positivity')
    d0=div(I(0))
    dl=div(l)/(1-l)
    dw=div(w)/(w-1)
    gamma=(t(w)-t(1))/(H-E)
    lam=((1+xi)*div(E)+eta*(1-r))/(1-E)
    J=t(1)-t(r)-1+r
    require((t(r)-C-E).l>0,'omitted positions')
    m=I('.994')
    require((d0-1-C).l>0,'cost of extra positions')
    require((w-1-eta*(d0-1+r)).l>0,'uncovered exterior positions')
    require((H-E).l>0 and (m-1).u<0,'positive scales')
    # Below 1 the field payment at v=0 can be negative.
    # Bound it by its value at 1 minus its slope times the deficit.
    slope=(C+E)/(H-E)
    require((1-eta*(2*dl+dw+slope)).l>0,'rank surplus with linear term')
    require(f(I(1),I(0)).l>0,'constant term')
    margins=[]
    for a,y,u in [(I(1),I(0),I(0)),(z,I(0),I(0)),(z,l,I(1)),
                  (b,l,I(1)),(b,v,I(1)),(H,v,I(1))]:
        t0=f(a,y)+xi*f(a,u)-lam*(a-1)
        max_y=l if y.u<l.l else y
        margins.append((t0+1-max_y+eta*(a-H+J)).l)
        margins.append((t0+eta*m*(a-1)).l)
        margins.append((f(a,u)-m*(a-1)).l)
    print('Minimum interior margin',float(min(margins)))
    require(min(margins)>0,'interior charged levels')
    # On the low exterior branch the test is exactly zero at E.
    gap=(lam*(1-k)-(1+xi)*div(k)-gamma*(k-E)-eta*(1-r)).l
    # On the high exterior branch the test is exactly zero at 1.
    top=((lam-1)*(1-k)-(1+xi+eta)*div(k)).l
    print('Exterior margins at k',float(gap),float(top))
    require(gap>0 and top>0,'exterior branches')
    R=I(*normal_tail())
    G=s+(2*e-T(e)-c)/3
    B=s-c-T(s*H)
    require(0<R.l<=R.u<s.l and G.l>B.u,'entropy parameters')
    bound=(G-(s+63*R)/32)/(G-B)
    require(Q('.23822822804354')<bound.l<=bound.u<Q('.23822822804359'),'density')
    print('0.23822822804354 < sufficient threshold < 0.23822822804359')
if __name__=='__main__':
    certify()
