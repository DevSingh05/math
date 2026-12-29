"""Rational bounds for retaining the first-stage kernel and counting both line ranks."""
from pathlib import Path
from runpy import run_path
from contextlib import redirect_stdout
from io import StringIO
if not __debug__:
    raise RuntimeError('Run with assertions enabled.')
base=Path(__file__).with_name('prices.py')
with redirect_stdout(StringIO()):
    env=run_path(str(base))
for name in ('Box','tail','k','p','Dstar','R','z','ln2','v12','v41','tau','slope','origin','G','inv'):
    globals()[name]=env[name]
h,lam,mu,eps,theta=map(Box,('.17254775308145','1.16033933993628e-12','4e-6','2e-9','.01'))
d=8-2*h
t=Box('2.48927821894702e-15')
extra=Box('4e-14')
cap=t+extra
s=tail(4-h)
Q=k/(s-R)
def U(x):
    return G(h,x)
def dual(x):
    return G(d,x)
Jtau=Q*(tail(Box('3.997')-h)-tau)
J98=Q*(Box('.02')-tail(inv(Box('.02'))+h))
assert 233<Q<234 and Jtau>z and Jtau>k+224*(tau-R) and J98>z
assert 0<t<cap<eps<tau
# Section 43 supplies the unchanged chord estimates.
assert z-4*R>Box('.0056')+mu and z-Box('.005')>Box('.00042')+mu
assert v12>Box('.00042')+mu and v41>Box('.0000137')
assert v41>Box('4.9e-7')+slope*Box('.41')+mu
assert v41>lam+mu and Box('.15')*mu>Box('4.9e-7')
r=Box('.0003')
shift=Box('1e-20')
assert 10*mu<r-lam and Box('.003')>slope+lam
assert Dstar>100*r and r/2<z and Box(1)/(2**100*ln2)<shift

start,raised,pair,second=map(dual,(t,cap,theta*eps,Box('.45')))
assert dual(eps)-raised>Box('.32')
assert U(Box('.4'))*(1-theta)>Box('.45')>2*theta*eps
assert U(Box('.499999'))*(1-theta)>1-tail('.158')
assert tail(Box('.03'))<Box('.49') and h>Box('.06')
assert Box('.5')-shift-Box('5e-7')>Box('.499999')
assert Box('.9')*Box('5e-7')*Box('5e-7')>extra
assert ln2/2<Box('.35')
small=Box('1e-18')
assert dual(t+small)-start>Box('1.78e13')*small/Box('.9')
assert raised-start>Box('3e12')*extra/Box('.9')
assert Box('3e12')*Box('3e12')*small>1
square=Box('.35')/(4*Box('1.78e13'))
for name,margin in [
        ('Y',U(Box('.4'))+second+pair-Box('2.30')),
        ('P low',U(Box('.4'))+second+start-Box('1.8')),
        ('P capped',U(Box('.41'))+second+raised-2),
        ('P at one half',start+t-tail(h)-tail(d+Box('.158'))-square-shift)]:
    print(name,margin.fmt(32))
    assert margin>0

M=Q+lam*R*Q/k
assert M<234 and M<8*10**7*mu
assert Q-lam-Box('3.75')*mu>232
assert 232-M*Box('.9')>20
slack=lam*(Box('.5')-shift)-M*t
assert slack>Box('.35')*lam*lam/80
loss=lam*R/(32*Dstar)
new=origin-loss
old=origin-Box('1.1603393399366e-12')*R/(32*Dstar)
ceiling=2*R*tail(8-h)/(s-R)
for name,x in [('adjusted price',M),('payment slack',slack),('old guarantee',old),
               ('new guarantee',new),('increase',new-old),('distance to 31p/32',loss),
               ('equivalent fraction',loss/(loss+p/32)),('Gaussian comparison',ceiling)]:
    print(name,x.fmt(48))
assert (loss/(loss+p/32))/ceiling<1+Box('5e-13')
assert new>Box('.238263763743146524151376251843')
assert new-old>Box('1e-29')
print('All rational checks passed.')
