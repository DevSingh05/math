"""Independent integer bounds for the finite examples in the interpolation paper.
Run with Python 3.10+ and assertions enabled. All displayed decimals are rounded.
"""
from fractions import Fraction as Q
from math import comb, isqrt
from collections import Counter


def degree(w, D):
    return (D - 1 - isqrt(16*w-1)) // 2


def entropy_interval():
    # H2(1/1024)+(1023/1024)log2(3) = 10 - (1023/1024) log2(341).
    p = 10**6
    n = (341**p).bit_length()
    return 10-Q(1023*n, 1024*p), 10-Q(1023*(n-1), 1024*p)


def bounds(w, weights):
    n = w-len(weights)
    d, t = degree(w, n+sum(weights)), isqrt(4*w)
    m = n-t
    counts = Counter({0:1})
    for a in weights:
        counts.update({k+a:c for k,c in counts.items()})
    H = 1 << 80
    b = [1]
    for i in range(1,t+1):
        b.append(b[-1]+comb(t,i))
    ratio = [(H*comb(t,i))//b[i] for i in range(t+1)]
    B = s = low = high = 0
    lo,hi = [],[]
    for j, mult in counts.items():
        k = d-j
        assert 0 <= k <= m
        N = comb(n,k)
        a = comb(m,k)
        weighted = total = 0
        # Multiply each term of the binomial sum by the rounded ratio.
        for i in range(k+1):
            total += a
            if i <= t:
                weighted += a*ratio[i]
            a = a*(k-i)//(m-k+i+1)
        B += mult*N
        s += mult*total
        lo.append(Q(weighted, H*N))
        hi.append(Q(weighted+total, H*N))
        low += mult*weighted
        high += mult*(weighted+total)
    left,right = entropy_interval()
    assert 2*Q(low,H)>s*right
    simple = (s*left/(B*min(hi)),s*right/(B*min(lo)))
    refined = (2-(2*Q(high,H)-s*left)/(B*max(lo)),
               2-(2*Q(low,H)-s*right)/(B*max(hi)))
    print('w', w, 'exceptional weights', weights, 'd',d,'t',t)
    for label,(a,b) in [('minimum',simple),('refined',refined)]:
        assert 0 <= b-a < Q(1,100000)
        print('  %s exponent, enclosing interval [%.7f, %.7f]' %
              (label, (a*10**7//1)/10**7, (b*10**7//1+1)/10**7))
    table = {32: (16280, 16280), 4096: (19859,18080), 100000:(20432,18253)}
    for (a,b), whole in zip((simple, refined), table[w]):
        assert 2*whole-1 < 20000*a < 20000*b < 2*whole+1
    if w==32:
        assert (d,t,B,s)==(4,11,35960,7547)
        assert Q(3037**2*250000**2*w,1) < 2**(2*w) <= 3038**2*250000**2*w
        assert min(lo)*B/s > Q(979,1000)
        assert Q(1596,979) < Q(1631,1000)
        assert 2*6634 < Q(369*B,1000) <= 2*6635
    if w==100000:
        assert simple[0]>2
    assert refined[1] < 2-Q(1,32)


def width_scan():
    # Move between adjacent Pascal entries without constructing each row.
    k = 0
    B = 1
    last_failure = None
    for w in range(16,65536):
        j = degree(w,w)
        if w > 16:
            assert j==k or j==k+1
            B = B*w//(w-j if j==k else j)
        k = j
        if w%4096==0 or w in (32671,32672,65535):
            assert B==comb(w,k)
        # Use the leading 64 bits to compare squares, falling back to exact.
        u = 250000*(B//64)
        shift = max(0,w-64)
        v = u >> shift
        if v*v*w >= 1 << (2*(w-shift)):
            continue
        if (v+1)**2*w <= 1 << (2*(w-shift)) or u*u*w < 1 << (2*w):
            last_failure = w
    print('Last failure of the unweighted width inequality through 65535:',last_failure)
    assert last_failure == 32671


def leakage_example():
    # The two possible samples correspond to L=0 and L=1, F=L(uv+z).
    # At fixed (u,v) the three entries are Z0,Z1,Z2 in the manuscript.
    slices = [[(0, (L,0), L*u*v) for L in (0,1)]
              for u in (0,1) for v in (0,1)]
    def entropy(values):
        return int(values[0]!=values[1])
    def increments(pair):
        prefix = [entropy([sample[:i] for sample in pair]) for i in range(4)]
        return [b-a for a,b in zip(prefix,prefix[1:])]
    assert all(increments(pair)==[0,1,0] for pair in slices)
    # Each whole table is a function of L. The last table also determines L.
    tables = [tuple(tuple(a[j] for a in samples) for j in range(3))
              for samples in zip(*slices)]
    assert increments(tables)==[0,1,0] and entropy([x[-1] for x in tables])==1
    assert Q(1,4) <= sum(increments(tables))
    print("Four-bit prefix example passed. The last top has one bit, its conditional table has zero.")


if __name__ == '__main__':
    leakage_example()
    for case in [(32,()),(4096,(2,3)),(100000,(9,9,9))]:
        bounds(*case)
    width_scan()

