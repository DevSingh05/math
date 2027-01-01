"""Supplement to upper54.py. Run with python3 -IB uniform.py."""
from pathlib import Path
from runpy import run_path
from io import StringIO
from contextlib import redirect_stdout
if not __debug__:
    raise RuntimeError('Run with assertions enabled')
root=Path(__file__).resolve().parent
src=run_path(str(root/'upper54.py'))
F,xi,r,s,upper,rate,tailupper,sizes,spreads=[src[x] for x in
    ('F','xi','r','s','upper','rate','tailupper','sizes','spread')]
cut=F('-.8')
u=rate(cut)
assert u < F('1.2e-7')
assert 2*u < F('.000001')
assert 1-2*u > F('.84') and 1-u > F('.92')
assert (4*(1-r)+r*cut)<0 and u < xi**600
assert tailupper(0) < xi**12
# Integral of exp((4-L)x-x^2/2) on the real line.
assert all(F('3.81')<=F(L,src['T'])<=F('4.93') for L,_,_ in src['M'])
assert F('2.507')**2>2*src['pi2']
assert F('2.507')*upper(F('.93')**2/2)<4
assert 8*u < F('1e-6')
assert F('4e-6')-F('2e-6')-F('1e-6')>0
def ceil12(v):return -((-v*10**12)//1)
print('Bounds in trillionths on Q and normalized increment loss',ceil12(u),ceil12(8*u))
# All n>=631 and late n>=61. Slopes of minus log density at t-.01.
ranges=[(90,-211),(150,-316),(240,-432),(360,-553),
        (470,-645),(560,-712),(630,-760),(None,-800)]
n=61
for end,tm in ranges:
    t=F(tm,1000)
    if end:
        assert n<=end and rate(t)<xi**(10*end)
    else:
        assert n==631 and t==cut
    y=t-F('.01')
    slope=F('3.81')*n-4+y-F('4.93')*F('8.57')*upper(-F('4.93')*y)
    print('Sizes',n,'through',end,'slope >',int(slope))
    assert slope>100
    if end:
        n=end+1
# Early n from 61 through 630 can use just two cuts.
for n,end,t in [(61,300,F('-.35')),(301,630,F('-.65'))]:
    for b,(_,sh) in zip(sizes,spreads):
        assert tailupper((4*(1-r)+r*t+sh*F('1.5'))/b)<xi**(3*end)
    y=t-F('.01')
    slope=F('3.81')*n-4+y-F('3.91')*F('2.37')*upper(-F('3.91')*y)
    assert slope>100
    print('Early sizes',n,'through',end,'slope >',int(slope))
assert F('.84')*F('1.5')>1
assert tailupper(F('-1.5'))<F('.07')
assert src['lower'](1) > F('2.5')
# Early n 5 through 60 still use the prior proof's first two ranges.
for k in range(4):
    assert src['events'][k][1][1]==60
    assert all(F(t,1000)>cut for _,_,t in src['events'][k][:2])
# Retain more digits of the opposite-layer calculation in upper54.py.
from math import isqrt
S,T,lists,M,cuts,lower,cdf=[src[k] for k in ('S','T','lists','M','cuts','lower','cdf')]

def check_eta():
    xs=list(map(F,['-2.60509671740','-2.46343148349', '-2.35893460473', '-2.27538150032', '-2.20536986934', '-2.14487555092', '-2.09145806309', '-2.04352146315', '-1.99996270492']))
    for d in range(2,11):assert tailupper(xs[d-2])<1-xi**d
    def expo(z):return -4*(1+r)*z+s*s*z*z/2
    roots=[F(isqrt(int(S*S*(1-u*u))),S) for u in sizes]
    assert all(z>0 and z*z<=1-u*u for z,u in zip(roots,sizes))
    ls=[(F(L,T),F(raw,S),xs[d-2]) for (L,raw,m),(_,_,d) in zip(lists,M)]
    linear=0
    for i,(l,raw,x) in enumerate(ls):
        j=sum(i>=cut for cut in cuts[1:])
        y=(x-sizes[j]*(4+r*l))/roots[j]
        assert y<0
        linear+=raw*lower(expo(l))*F(cdf(y*S//1),S)
    quad=sum(raw*n*upper(expo(l+k)) for l,raw,x in ls for k,n,y in ls)
    print('Opposite layer fraction, lower in units of 10^-30',int((linear-quad)*10**30))
    assert linear-quad>F('6.2097402078e-17')


check_eta()
# Upper bound with no constant repair charge.
with redirect_stdout(StringIO()):
    env=run_path(str(root/'prices.py'))
p,B=env['p'],env['Box']
eta=B('6.2097401e-17')
old=p-(p-B(1)/2**78)/(32*(1-eta))
new=p-p/(32*(1-B('6.2097402078e-17')))
low=B('0.23826376374314652446312625184414661')
print('Upper expression',new.fmt(43))
print('Improvement', (old-new).fmt(43))
print('Gap to the lower estimate in Theorem 164', (new-low).fmt(43))
assert old-new>B('1.11683e-25')
assert new<B('.238263763743146560323762169')
assert new-low<B('3.586064e-17')
