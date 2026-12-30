"""Additional rational inequalities for the common-line rank comparison."""
from pathlib import Path
from runpy import run_path
from io import StringIO
from contextlib import redirect_stdout
prices=Path(__file__).with_name("prices.py")
with redirect_stdout(StringIO()):
    base=run_path(str(prices))
B=base['Box']
tail=base['tail']
def decay(x):
    term=total=B(1)
    for i in range(1,261):
        term*=-x/i
        total+=term
    return total
c=B('7.827451')
g=decay(c*(c/2-B('1.56')))
assert tail('1.56')<B('.06') and tail('.26')<B('.4')
assert tail(8-B('1.56'))<base['tau']
assert 234*g<B('.002')
F0=tail(c-B('1.56'))+B('.06')*g
F4=tail(c-B('.26'))
assert F0<B('2e-9') and F4<B('1e-13')
assert 234*B('2e-9')<base['Dstar']*B('1e-4')
assert 234*B('1e-13')<base['Dstar']*B('1e-8')
assert B('2e-9')<base['tau']
assert 10**4<2**14 and 1/base['ln2']<2
assert B('.441')-B('.01')-B('1e-4')*16>B('.4')
print('F(0) upper',F0.fmt(33))
print('F(.4) upper',F4.fmt(33))
print('scaled derivative upper',(234*g).fmt(33))
print('All additional relaxation inequalities passed.')
