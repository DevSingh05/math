"""Second, independent check: build the weight enumerator directly with sympy.

Run: pip install sympy; python check_direct.py   (a few seconds)
"""
from sympy import symbols, Poly, expand, Rational

y = symbols('y')
n, m = 102, 17
f = 1 + 3*y**2                 # x^2 + 3y^2 at x = 1
g = y**2 * (1 - y**2)**2       # y^2 (x^2 - y^2)^2 at x = 1
basis = [Poly(expand(f**(n//2 - 3*j) * g**j), y) for j in range(m + 1)]
c = []
for i in range(m + 1):         # force A_0 = 1 and A_2 = ... = A_34 = 0
    s = sum(c[j] * basis[j].coeff_monomial(y**(2*i)) for j in range(i))
    c.append(Rational((1 if i == 0 else 0) - s, basis[i].coeff_monomial(y**(2*i))))
W = Poly(expand(sum(c[j] * basis[j].as_expr() for j in range(m + 1))), y)
A = [W.coeff_monomial(y**k) for k in range(n + 1)]
assert A[0] == 1 and all(a == 0 for a in A[1:36]) and sum(A) == 2**n
print('A_36 =', A[36])
print('A_38 =', A[38])
assert A[38] == -340151816916450
