"""Uniform rank and charge comparisons over the entire bracket of the saddle."""
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from runpy import run_path

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")
with redirect_stdout(StringIO()):
    env=run_path(str(Path(__file__).with_name("prices.py")))
for name in ('Box','tail','k','p','Dstar','R','z','ln2','v12','v41','tau','slope','origin','G','inv'):
    globals()[name]=env[name]

def bracket(lo,hi):
    return Box(Box(lo).a,Box(hi).b)

lo,hi=map(Box,('.172547','.172549'))
# Each call of tail and G uses a point argument, apart from inversion brackets.
Q=bracket(k/(tail(4-hi)-R),k/(tail(4-lo)-R))
lam=bracket('1.16033933993625542842782e-12','1.16033933993625542842784e-12')
M=Q*(1+lam*R/k)
mu,eps,cap=map(Box,('4e-6','2e-9','4e-14'))
tp=eps/100
Jtau=Q*(tail(Box('3.997')-lo)-tau)
J98=Q*(Box('.02')-tail(inv(Box('.02'))+lo))
assert 233<Q<234 and 233<M<234
assert Jtau>z and Jtau>k+224*(tau-R) and J98>z
assert 0<lam/M/2<cap<eps<tau
assert z-4*R>Box('.0056')+mu and z-Box('.005')>Box('.00042')+mu
assert v12>Box('.00042')+mu and v12>Box('5e-6')+slope*Box('.12')+mu
assert v41>Box('.0000137') and v41>Box('4.9e-7')+mu
assert Box('.14')*mu>Box('4.9e-7')
assert Box('.003')>slope+lam and v41>lam+mu
assert tau>0 and Box(1)/2>Box('.441')
assert ln2/2*Box('.01')<Box('.059')*Box('.059')
assert Box('1e-8')<Box('.441')*Box('1e-6')
assert Box('.441')*(1-Box('22e-6'))>Box('.44')
assert tail('.16')<Box('.439') and tail(8-hi-Box('.16'))<cap
assert Box('.01')>cap+mu/M
assert z>lam/2+mu
assert Box('1e8')<2**27 and 1/ln2<2
assert Dstar*Box('1e-8')/2>234*cap
assert Dstar/2>29*Box('.0002')
assert Box('.0002')>10*mu and Box('.0002')*Box('.04')>mu
assert M>lam+5*mu and M<8*10**7*mu
dmin,dmax=8-2*hi,8-2*lo
hmin=G(lo,Box('.4'))
dyad=G(dmin,eps)-G(dmax,cap)
assert dyad>Box('.32')
assert hmin>Box('.45')>3*tp
assert hmin+G(dmin,Box('.45'))>Box('1.2')
assert hmin+G(dmin,Box('.45'))+G(dmin,tp)>Box('2.30')
assert (1+1/Box('.45'))/(2*Box('.4'))<5
assert (1+1/Box('.45'))*tp/2<Box('.01')
old=origin-Box('1.16033933993628e-12')*R/(32*Dstar)
new=origin-lam*R/(32*Dstar)
assert new>Box('.23826376374314652415137625184414661')
assert new-old>Box('7.76e-31')
for label,value in [('Q',Q),('chord slack',Jtau-k-224*(tau-R)),
                    ('old guarantee',old),('new guarantee',new),('increase',new-old)]:
    print(label,value.fmt(53))
print('All uniform charge checks passed.')
