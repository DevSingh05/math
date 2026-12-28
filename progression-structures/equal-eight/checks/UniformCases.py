"""Generate the constant-length-eight count matrices directly."""
from itertools import permutations,product
from math import gcd
from collections import Counter
from sys import stderr

def cross(a,b):
    return tuple(a[i-2]*b[i-1]-a[i-1]*b[i-2] for i in range(3))

def vector(m):
    for i,j in permutations(range(3),2):
        s=cross(m[i],m[j]); g=gcd(*s)
        if g:
            return tuple(v//g for v in s)
    raise AssertionError('rank too small')

def run():
    rows=[(a,b,8-a-b)for a in range(9)for b in range(9-a)]
    cc=Counter()
    for m in product(rows,repeat=3):
        t=sum(m[i][i]for i in range(3))
        if t not in (6,10):continue
        if any(m[i][i] == 8 or not any(m[j][i] for j in range(3) if j!=i)for i in range(3)):continue
        if sum(a*b for a,b in zip(m[0],cross(m[1],m[2]))):continue
        if any(tuple(tuple(m[i][j]for j in p)for i in p)<m for p in permutations(range(3))):continue
        k=vector(m)
        z=vector(tuple(tuple(m[i][j]-(t-8)*(i==j) for j in range(3))for i in range(3)))
        cc[t,'before']+=1
        if any((x-y)%2 for x,y in zip(z,k)):continue
        cc[t,'after']+=1
        print(t,(t-8)*8,*sum(m,()),*k,*(x%2**64 for x in z),((t-8)//2)%2**64)
    print(cc,file=stderr)
run()
