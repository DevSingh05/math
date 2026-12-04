"""Check S(k) = T(k) (Math.SE 886041) for small k, with L = k! and with L = lcm(1..k)."""
from math import factorial, lcm
from functools import reduce

def beta(n, k): return max(d for d in range(1, k + 1) if n % d == 0)

for k in range(1, 9):
    for name, L in (('k!', factorial(k)), ('lcm(1..k)', reduce(lcm, range(1, k + 1)))):
        if L > 50000: continue
        S = sum(beta(n, k) for n in range(1, L + 1))
        T = len({i * j for i in range(1, k + 1) for j in range(1, L + 1)})
        assert S == T
        print(f'k = {k}, L = {name} = {L}: S = T = {S}')
