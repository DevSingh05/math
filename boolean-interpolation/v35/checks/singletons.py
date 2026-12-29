"""Rational checks for the unrestricted list ceiling and the single-hit saving."""
from pathlib import Path
from runpy import run_path
from contextlib import redirect_stdout
from io import StringIO
import sys
if not __debug__:
    raise RuntimeError("Run with assertions enabled.")
base=Path(__file__).parent
sys.path.insert(0,str(base))
from supremum import LENGTHS,masses
from attain import A,D,S,exponential
with redirect_stdout(StringIO()):
    env=run_path(str(base/'prices.py'))
for name in ['Box','tail','p','Dstar','R','z','root','P','ln2']:
    globals()[name]=env[name]
def e(x):
    # The input and function are both enclosed by increasing endpoint bounds.
    x=Box(x)
    low=exponential(x.a,P)[0]
    high=exponential(x.b,P)[1]
    return Box(low*P//S,-(-high*P//S))
B=Box
r=B('.000032')
phi=e(-8)/root
assert z>B('.007') and Dstar<B('.04') and R<r and p>B('.245')
assert 2*r/B('.007')+31*r<B('.011')
assert 1-e('-.023')>B('.022')
assert B('.023')/(e(4)-1)<B('.00044')
assert B('.023')+B('.00044')<B('.024')
assert (e('-3.5')*(1-tail(3)-tail(5))-e(-8))>1/B(35)
assert 35*e('-3.5')*tail(3)/(1-e(-8))<B('.0015')
assert 1/(1-e(-8))<B('1.001') and 31/(1-e(-1))<50
assert 4/(1-e(-1))<50 and 50*B('1.25')*35*r<B('.08')
assert 35*phi*(B('1.001')*e(-2)*B('.024')/4+50*B('.00044')*B('.24'))<B('.0001')
assert B('.007')*B('.92')-B('.0015')-B('.0001')>B('.0048')>B('.1')*B('.04')
imax=B('.00044')
assert B('87.5')*imax<B('.04')<1-e('-.042')
assert 32*B('.042')/8/4<1 and r/(1-r)<B('.001')
assert 6**50 > (2**13)*5**50 and 3**5<2**8
assert B('.96')*(B('.5')-r)*e(4)*e(-imax*e(4))>25
assert 2*r+B('1.64')/4<B('.411')
assert r/(B('.26')-B('.411')/25)<B('.00014')
assert B('.00014')/B('.96')+r<B('.00018')<tail(3)*(1-e('-.2'))
sy=B('.00018')
i0=B('3.030072e-17')
assert B('.26')*(B('.0015')+35*sy)<B('.0048')
assert B('.0015')+35*sy<2*B('.0048')
assert 4*B('1.001')*r<B('.00014')
assert B('.00014')*sy/i0<29900**2 and 1/(2**94*i0)<B('.00001')
assert tail('1.5')<B('.067') and 1-2*tail('.1')>B('.07')
assert 2*r/B('.193')<B('.00036') and B('1.64')/B('.193')<9
assert B('.00115')/B('.035')<B('.04') and B('301')/B('.035')<9000
assert e('12.925')*(1-tail('.5')-tail('6.5'))>200000
assert B('.00036')/25+B('.04')/200000<B('.000015')
assert B(9)/25+B(9000)/200000<B('.41')
assert B('.4')*e(-4)+500*e(-8)<B('.2')
assert 7*e('-2.2')>e(-24)*B('24')
assert phi*e(32)*e('-.9')*(e('-.5')-e(-8))/8>B('3.2e8')
assert B('.2')*e('7.8')<500
assert B('3.03007275584e-17')+500*e(-64)+B('1.6')*e('-54.6')/7<B('3.030073e-17')
left=D*82//1000
reward=0
for m,l in zip(masses(),LENGTHS):
    take=min(left,m)
    left-=take
    reward+=take*exponential(-8*l,A)[1]
    if not left:
        break
assert not left and reward*10**21<30295*D*S
ratio=1-B('.000015')-B(30000)/B('3.2e8')
assert B('3.030073e-17')/ratio<B('3.0305e-17')
assert B('3.0295e-17')/ratio<i0
assert (B('3.030073e-17')-B('.41')*i0/4)/(ratio-B('.41')/4)<B('3.031e-17')
assert B('3.031e-17')*e('31.2')<B('.002')
k=70000000000
eta=1/B(2*(k-103))
assert 1/root<B('.4')
def weight(j):
    x=B(j)/100
    return e(-B('.08')*e(B('3.9')*x))
t=B('.5')
last=B('.5')
for j in range(120):
    curr=tail(B(j+1)/100)
    t+=(last-curr)*weight(j)
    last=curr
t+=last*weight(120)
assert t<B('.70')
assert B('.70')*eta*e(B('4.076')*B('4.076')/2+4*B('4.076'))<B('.244')
assert eta*e(24)/(1-e('-.608'))*(B('.4')/(8*e(1))+1/(18*e(2)))<B('.011')
assert (B('.233')*(B('.9999')*i0-B('3.007e-17'))-B('.501e-19'))/32>B('8e-23')
print('Prefix reward through .082 bounded by',B(reward*P//(D*S),-(-reward*P//(D*S))).fmt(29))
print('Single-hit volume factor bounded by',t.fmt(12))
print('All list comparisons passed')
