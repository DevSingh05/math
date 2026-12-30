"""Arithmetic checks for Section 15. Run with Python 3 and assertions."""
from fractions import Fraction as F
from pathlib import Path
from re import search
from math import factorial

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
log = Path(__file__).resolve().parents[1]/'reports'/'EveryStep.log'
match = search(r'row mass (\d+/\d+) upper (\d+/\d+)',log.read_text())
mass,cost = map(F,match.groups())
eps = F(1,10**9)
assert mass <= 1 and cost < F('.876826705')
pi_hi = F('9.86960441')
assert F('1.0443')**16 > 2
assert F('.684')**16 > F(2,3)**15
assert F('1.0443')+F('.684')/15 < F('1.09')
assert 1+F('1.39')/16+(F('1.39')/16)**2/2 > F('1.09')
assert (F('.122')-F('1.39')*F('.087'))/16 > F('.00006')
assert (sum(F(24**i, factorial(i)) for i in range(26))
        > 3000000001)
assert F('0.4')*4*pi_hi*F('1.001')**2*F('.124') < 2
assert F(26,3)<9 and F(-16,3)<-5
for B,eta,beta,b,A in [
    (F('1.25805'),F(1,10**10),550,540,60000000),
    (F('1.2580504'),F(2,10**12),12,11,3000000000)]:
    assert b<beta
    assert 8*B**2 < 13*(1-eps)
    assert B**2*(F(1,4)+F('.000006'))<F('.4')*(1-eps)
    margin = (1-eps)*(1-beta*eps)*F('6.84825')/(2*pi_hi)-B**2*F('.876826706')/4
    assert margin>9*F(1,10**10)
    s=eta/4
    assert F('.25')+eta+34*s<F('.26')
    assert F('.25')+eta+35*s<F('.251')
    assert F('.75')-30*s>F('.748')
    assert F('1.5')-33*s>F('1.49')
    assert F(2)*(1-F(1,3)+F(1,10)-F(1,42))-F(48,A)>F('1.48')
    assert 35*s < F('.74')*F('.087')/A < F('.00006')
    gain=b*eps*F('.74')*F('.0869')*A
    assert gain>F('2.05')
    print('B',B,'eta',eta,'comparison gap',margin,'digit coefficient at least',gain)
print('Exact pre-error cost',cost)
