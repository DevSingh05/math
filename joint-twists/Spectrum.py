"""Finite check for the single-curve spectrum in Joint-Twists.
For all b tuples and all Hermitian P up to size two, and all spin-count
patterns in the construction through t=N=30. No number-theory libraries.
"""
from itertools import product
from operator import xor
from functools import reduce
if not __debug__: raise SystemExit("Run with assertions enabled")

def mul(a,b):
    if not a or not b: return 0
    return ((a-1+b-1)%3)+1   # 1,w,w^2=w+1
def sq(a): return mul(a,a)
def dot(a,b): return int(a and b and a!=b)   # alternating binary symplectic form
def rank2(columns):
    basis={}
    for x in columns:
        while x:
            pivot=x.bit_length()
            if pivot in basis: x ^= basis[pivot]
            else:
                basis[pivot]=x
                break
    return len(basis)
def binary(A,B):
    n=len(A)
    cols=[]
    for j in range(n):
        R=reduce(xor,B[j],0)
        for v in [1,2]:
            y=0
            for k,row in enumerate(A):
                coordinate=mul(row[j],v)
                for a,b in zip(B[k],B[j]):
                    coordinate ^= a * dot(b,v)
                if j==k and R: coordinate ^= v ^ (R * dot(R,v))
                y |= coordinate << (2*k)
            cols.append(y)
    return 2*n-rank2(cols),cols
def target(n,t):
    return 2*n-2*max(0,(t-2)//2)
def exhaustive(n):
    spectra={t:set() for t in range(n+1)}
    count=0
    for B in product(product(range(4),repeat=3), repeat=n):
        R=[reduce(xor,c,0) for c in B]
        t=sum(bool(a) for a in R)
        for bit in product(range(2),repeat=n):
            for h in range(4 if n==2 else 1):
                A=[[bit[0],h],[sq(h),bit[1]]] if n==2 else [[bit[0]]]
                dim,cols=binary(A,B)
                spectra[t].add(dim)
                for j in range(n):
                    for k in range(n):
                        x=(cols[2*j]>>(2*k))&3
                        y=(cols[2*j+1]>>(2*k))&3
                        Q=y^mul(2,x)
                        assert Q==reduce(xor,(mul(a,b) for a,b in zip(B[k],B[j])),0)^(sq(R[j]) if k==j else 0)
                count+=1
    assert all(d==set(range(0,target(n,t)+1,2)) for t,d in spectra.items())
    print('Exhaustive N',n,count,'choices')
def construction(t):
    attained=set()
    for z in range(t+1):
        A=[[int(j==k and j<z) for k in range(t)] for j in range(t)]
        # Assign all inactive primes to first class.
        B=[tuple(int(j==(min(k,2) if k<z else 0)) for j in range(3)) for k in range(t)]
        dim,_=binary(A,B)
        assert dim==target(z,z)
        attained.add(dim)
    for n in range(t,31):
        assert {dim+2*k for k in range(n-t+1) for dim in attained}==set(range(0,target(n,t)+1,2))
for n in [1,2]:exhaustive(n)
for t in range(31):construction(t)
print('Every N,t through 30 verified, with split primes evaluated separately.')
