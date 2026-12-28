"""Independent integer check, no symbolic algebra required."""
from math import isqrt
d,p=23,691
assert all(p%i for i in range(2,isqrt(p)+1)) and p%d==1 and p%(d*d)!=1
def mul_x(v):
    a,b,c=v
    return -c,a+c,b
def add(v,w): return tuple(a+b for a,b in zip(v,w))
def det(A):
    a=[list(row) for row in A]
    sign=prev=1
    for i in range(len(a)-1):
        if not a[i][i]:
            z=next(k for k in range(i+1,len(a)) if a[k][i])
            a[z],a[i]=a[i],a[z]
            sign=-sign
        el=a[i][i]
        for j in range(i+1,len(a)):
            for k in range(i+1,len(a)):
                n=a[j][k]*el-a[i][k]*a[j][i]
                assert n%prev==0
                a[j][k]=n//prev
            a[j][i]=0
        prev=el
    return sign*a[-1][-1]
v=(0,0,0)
for i in range(23): v=add(mul_x(v),(1,0,0))
M=[v,mul_x(v),mul_x(mul_x(v))]
print('Cyclotomic sum in cubic algebra, norm',v,det(M))
assert det(M)==p
cols={(a,b):[int(a*i%d+b*i%d < d)-1 for i in range(1,12)] for a in range(1,23) for b in range(1,23) if (a+b)%23}
minor=[cols[(1,i)] for i in range(2,12)]+[cols[(2,22)]]
print('Determinant',det(minor))
assert det(minor)==3
z=[1,1,1,1,2,1,2,1,1,2,2]
assert all(sum(x*y for x,y in zip(z,v))%3==0 for v in cols.values())
print('Mod 3 columns checked',len(cols))
assert len(cols)==462
g=next(t for t in range(2,p) if all(pow(t,(p-1)//r,p)!=1 for r in [2,3,5,23]))
logs={pow(g,k,p):k%d for k in range(p-1)}
assert len(logs)==690
pairs=[(logs[x],logs[(1-x)%p]) for x in range(2,p)]
for a,b in cols:
    # j(a,b)=negative sum of powers of zeta. Reduce distinct powers modulo Phi before evaluation.
    v=[0]*23
    for r,s in pairs:
        v[(a*r+b*s)%23]-=1
    u=[vi-v[-1] for vi in v[:-1]]
    assert (sum(u)-1)%23==sum(i*c for i,c in enumerate(u))%23==0
print('Signed binary congruences verified, primitive generator',g)
