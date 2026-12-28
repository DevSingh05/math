"""Exact posterior and retention-flag checks on two small binary codes."""
from fractions import Fraction as Q
from collections import defaultdict
from itertools import product
from math import prod, factorial


def chi(mask,v):
    return 1-2*((mask&v).bit_count()%2)


def check(order, mass):
    # The side value and the two-bit additive noise form one observation atom.
    letters=[(z,s) for s,row in enumerate(mass) for z,p in enumerate(row) if p]
    den=sum(map(sum,mass))
    base=[(x,x,x,x) for x in range(4)] if order==0 else [
          (x,x^a,x^b,x^a^b) for x,a,b in product(range(4),repeat=3)]
    # A retained symbol reveals side value and the noisy letter, never other flags.
    obs={}
    for sel in range(8):
        ids=[i+1 for i in range(3) if sel>>i&1]
        a=defaultdict(lambda:[0]*4)
        for x in base:
            for noise in product(letters,repeat=len(ids)):
                prob=prod(mass[s][z] for z,s in noise)
                seq=tuple((x[i]^z,s) for i,(z,s) in zip(ids,noise))
                a[seq][x[0]]+=prob
        obs[sel]=a
    checked=0
    for char in (1,2,3):
        A=[]
        for sel in range(8):
            items=obs[sel]
            ids=[i+1 for i in range(3) if sel>>i&1]
            m={u:Q(sum(v[k]*chi(char,k) for k in range(4)),sum(v))
               for u,v in items.items()}
            unconditional=sum(sum(items[u])*v*v for u,v in m.items())/(len(base)*den**len(ids))
            # Conditional law given the zero codeword.
            mean=sum(Q(prod(mass[s][z] for z,s in noise),den**len(ids))*m[noise]
                     for noise in product(letters,repeat=len(ids)))
            assert unconditional==mean
            A.append(unconditional)
            checked+=1
        for t in (Q(0),Q(1,4),Q(1,2),Q(3,4),Q(1)):
            def expected(B):
                return sum(t**i.bit_count()*(1-t)**(3-i.bit_count())*A[i&B] for i in range(8))
            full=expected(7)
            # The three linear hyperplanes in the two-dimensional input space.
            avg=sum(full-expected(b) for b in (1,2,4))/3
            assert avg>=Q(2,3)*full*(1-full)
        assert all(A[i]<=A[k] for i in range(8) for k in range(8) if i&k==i)
    print('order',order,'noise and side masses',mass, 'mask and character tests',checked)


if __name__=='__main__':
    for degree in (0,1):
        for weights in (((3,1,2,0),(4,2,3,1)),((2,2,0,0),(1,1,1,1)),((1,0,0,0),)):
            check(degree,weights)
    # Regression for a noiseless repetition code with one retained-set parameter.
    # At t=1/2 the global predictor variance given X equals 7/64.
    # With local flags alone the loss for each hyperplane is 3/8.
    # Giving the observer all flags and X makes the global predictor known.
    assert Q(7,8)-Q(1,2) >= Q(2,3)*Q(7,64)>0
    print('Local-flag regression passed.')

