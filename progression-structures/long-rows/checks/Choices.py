"""Exhaust the ternary changes on one class and evaluate the examples."""
from itertools import product
from fractions import Fraction

def masks():
    for r in range(4):
        for j in range(8):
            for c in range(2):
                yield tuple(r+4*i for i in range(8) if ((i&j).bit_count()+c)%2==0)

def best(word):
    signs=[1-2*((word>>j)&1) for j in range(32)]
    total=sum(signs)
    results=[(total-2*sum(signs[i] for i in mask),mask) for mask in masks()]
    lead,mask=max(results,key=lambda item:abs(item[0]))
    return total,lead,mask

def check():
    w=[[1-2*((i&j).bit_count()%2) for i in range(8)] for j in range(8)]
    count=0
    for v in product([-1,0,1],repeat=8):
        a=[sum(u*x for u,x in zip(row,v)) for row in w]
        t=sum(x*x for x in v)
        assert sum(s*s for s in a)==8*t
        assert max(map(abs,a))**2>=t
        count+=1
    print(count,"ternary vectors passed the eight-row orthogonality check.")
    m=list(masks())
    assert all(set(m[i]) ^ set(m[i+1])==set(range(i//16,32,4)) for i in range(0,64,2))
    for mask in m:
        sites=[32*i+int(i in mask) for i in range(32)]
        assert all(31<=b-a<=33 for a,b in zip(sites,sites[1:]))
    print(len(m),"schedules counted with multiplicity,",len(set(m)),"distinct.")
    for word in (0xcccccccc,0xad4ad4ca,0x96a5695a):
        print(f'{word:08x}',best(word))
    for k in (1,4,8,16,32,64,128,256,512):
        print(k,"groups. Single-trial lower probability 1 / 24^k.",
              "Strict inequality 24^k < 2^(6k):",24**k<2**(6*k))
        assert Fraction(1,24**k)>Fraction(1,2**(6*k))

if __name__=='__main__':
    check()
