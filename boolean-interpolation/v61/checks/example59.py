"""Count every two-equation system on four bits, including singular ones."""
from fractions import Fraction as F
from itertools import product
from collections import Counter
if not __debug__:raise RuntimeError("Assertions required")
def rank(A):
    U={0}
    for x in range(16):
        if (A>>x)&1:
            U.update([y^(16+x) for y in U])
    return len(U).bit_length()-1
defect=[A.bit_count()-2*rank(A) for A in range(65536)]
best=defect.copy()
for j in range(16):
    for A in range(65536):
        if A>>j&1:
            best[A]=max(best[A],best[A^(1<<j)])
rows=[sum(1<<x for x in range(16) if (x&a).bit_count()%2==b)
      for a,b in product(range(16),range(2))]
masks=Counter(a&b for a,b in product(rows,repeat=2))
types=Counter()
for A,c in masks.items():types[A.bit_count(),rank(A)]+=c
assert types=={(0,0):93,(4,3):840,(8,4):90,(16,5):1}
adapt=F(sum(c*best[A] for A,c in masks.items()),32*1024)
fixed=max(0,F(sum(c*defect[A] for A,c in masks.items()),32*1024))
assert adapt==F(3,16384) and fixed==0
print('Systems by support size and rank',sorted(types.items()))
print('Adaptive optimum',adapt,'count optimum',fixed)
