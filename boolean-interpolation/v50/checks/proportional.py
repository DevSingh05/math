"""Interval checks for proportional use of the two mixed ranks."""
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from runpy import run_path
if not __debug__:
    raise RuntimeError('Run with assertions enabled.')
with redirect_stdout(StringIO()):
    env = run_path(str(Path(__file__).with_name('prices.py')))
for name in ('Box','tail','h','Q','k','p','Dstar','R','z','ln2','v41','U','dual','tau','slope','origin','new'):
    globals()[name] = env[name]
old = new
t,lam,mu,eps = map(Box,('2.48932270e-15','1.16033938e-12','2.4e-6','1.6e-9'))
r=Box('.0003')
cap=t+Box('4e-14')
assert 0<t<cap<eps<tau
start,raised,pair,second=map(dual,(t,cap,eps/2,Box('.2')))
assert dual(eps)-raised>Box('.32') and raised-start>Box('.12')
assert U(Box('.4'))>Box('.46') and Box('.46')/2>eps
assert 1/Box('.46')+Box('.5')<Box('2.7')
assert U(Box('.49'))/2>Box('.2')
for name,margin in [
        ('Y', U(Box('.4'))+second+pair-Box('2.41')),
        ('P low', U(Box('.4'))+second+start-Box('1.8')),
        ('P capped', U(Box('.41'))+second+raised-2),
        ('P at one half',1-tail(h)+second+start-2-Box('1e-10'))]:
    print(name,margin.fmt(32))
    assert margin>0
assert v41>Box('.0000137')>Box('4.9e-7')+slope*Box('.41')+mu
assert v41>lam+mu and Box('.205')*mu>Box('4.9e-7')
assert 10*mu<r-lam and Box('.003')>slope+lam
assert Dstar>100*r and r/2<z and Box(1)/(2**100*ln2)<Box('1e-12')
price=Q+lam+lam*R*Q/k
M=Box('233.063263227')+Box('2.7')*mu
assert price<Box('233.063263227') and M<234 and M<10**8*mu
slack=lam*(Box('.5')-Box('1e-12'))-M*t
assert slack>Box('2e-21')>lam*lam/1600
loss=lam*R/(32*Dstar)
new=origin-loss
for name,x in [('adjusted price',price),('payment slack',slack),('old guarantee',old),
               ('new guarantee',new),('increase',new-old),('distance to 31p/32',loss),
               ('equivalent fraction',loss/(loss+p/32))]:
    print(name,x.fmt(48))
assert new>Box('.23826376374314652415137')
assert new-old>Box('1.95e-23')
print('All rational checks passed.')
