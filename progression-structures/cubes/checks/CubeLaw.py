"""Exact distribution of sixteen affine readings by integer transforms."""
from collections import Counter
from fractions import Fraction

SIZE = 1 << 16

def transform(v):
    x = list(v)
    h = 1
    while h < len(x):
        for a in range(0,len(x),2*h):
            for i in range(a,a+h):
                u,v = x[i],x[i+h]
                x[i],x[i+h] = u+v,u-v
        h *= 2
    return x

def single(r):
    forms = [sum((b ^ ((i & a).bit_count()%2))<<i for i in range(16))
             for b in (0,1) for a in range(16)]
    assert len(set(forms)) == 32
    freq = Counter({SIZE-1:1})
    for _ in range(r):
        out = Counter()
        for word,mass in freq.items():
            for f in forms:
                out[word&f] += mass
        freq=out
    return [freq[i] for i in range(SIZE)]

def law(r,t,moments):
    order = 32**(r*t)
    counts = transform([n**t for n in moments])
    assert all(v >= 0 and v%SIZE == 0 for v in counts)
    counts=[v//SIZE for v in counts]
    assert sum(counts)==order
    half=SIZE//2
    gap15=sum(abs(half*(counts[i]+counts[i+half])-order) for i in range(half))
    gap16=sum(abs(SIZE*v-order) for v in counts)
    parity=sum(v for i,v in enumerate(counts) if i.bit_count()%2)
    neg=Fraction(parity,order)
    assert 1-2*neg == Fraction(moments[-1],32**r)**t
    if t==1: assert counts==single(r)
    return (Fraction(gap15,2*half*order),Fraction(gap16,2*SIZE*order),neg)

def main():
    print('degree blocks TV15 TV16 odd-parity probability')
    for r in [3,4]:
        v=single(r)
        moments=transform(v)
        assert moments[0]==32**r and min(moments)>=0
        assert Fraction(max(moments[1:-1]),32**r)==1-Fraction(2,2**r)
        assert Fraction(moments[-1],32**r)==(1 if r==3 else 1-2*Fraction(15*14*12*8,16**4))
        for t in [1,2,4,8,16,32,64,128]:
            row=law(r,t,moments)
            print(r,t,*[f'{float(x):.12g}' for x in row])
            if r==3: assert row[1]>=Fraction(1,2) and not row[2]
            if t>=64: assert row[0]<Fraction(1,1000)
if __name__=='__main__':
    main()
