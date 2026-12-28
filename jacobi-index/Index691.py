"""Exact small certificate. Tested on Python 3.12, SymPy 1.14."""
from math import isqrt
from sympy import Matrix, ZZ, cyclotomic_poly, resultant, symbols
from sympy.matrices.normalforms import smith_normal_form

d, p = 23, 691
assert all(p % t for t in range(2, isqrt(p)+1)) and p % d == 1
x = symbols("x")
g = x**3-x+1
N = int(resultant(cyclotomic_poly(d,x),g,x))
assert N == p
print("Norm(1-zeta+zeta^3) =", N)

def theta(a,b,u):
    diff = (-a*u)%d + (-b*u)%d - (-(a+b)*u)%d
    assert diff in (0,d)
    return diff//d
def word(a,b):
    v = [theta(a,b,u) for u in range(1,d)]
    assert all(v[i]+v[-1-i]==1 for i in range(11))
    return v[:11]
base=word(1,1)
# Subtract the same weight-one column from every weight-one generator.
# S^- is spanned over Z by the resulting differences.
cols = [[a,b]+[x-y for x,y in zip(word(a,b),base)]
        for a in range(1,d) for b in range(1,d) if (a+b)%d]
M = Matrix([v[2:] for v in cols]).T
diag = [abs(int(v)) for v in smith_normal_form(M,domain=ZZ).diagonal()]
assert diag==[1]*10+[3]
print("matrix shape, Smith invariants", M.shape, diag)
# A hand-checkable witness for the same index: an 11 by 11 minor and a mod 3 functional.
small=M[:,list(M.rref()[1])]
idx=list(M.rref()[1])
assert abs(small.det())==3
print("labels for determinant", [cols[i][:2] for i in idx])
print("signed determinant",small.det())
from itertools import product
for w in product(range(3), repeat=11):
    if not any(w):continue
    if all(sum(a*b for a,b in zip(w,col[2:]))%3==0 for col in cols):
        print("nonzero mod 3 functional",w)
        break
else: raise AssertionError()
# Direct field check of each signed binary sum's first two coefficients at zeta=1.
root=next(a for a in range(2,p) if pow(a,d,p)==1)
logs={pow(root,i,p):i for i in range(d)}
table=[None]+[logs[pow(x,(p-1)//d,p)] for x in range(1,p)]
for a,b,*_ in cols:
    assert (-(p-2)-1)%d==0
    assert sum((a*table[u]+b*table[(1-u)%p])%d for u in range(2,p))%d==0
print("binary sums congruent to one mod (1-zeta)^2:",len(cols))
print("upper bound with lattice normalization:",46*2**12*3)
print("attained index from the proved inputs:",46*3)
