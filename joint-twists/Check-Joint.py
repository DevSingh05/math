"""Finite tests of the joint dimension constructions. Python 3.10+, no packages.
Field elements 0,1,w,w+1 are represented by 0,1,2,3. Addition is xor.
The calculations test matrix identities, not existence of suitable primes.
"""
from itertools import product

MUL = ((0,0,0,0),(0,1,2,3),(0,2,3,1),(0,3,1,2))
BAR = (0,1,3,2)

def outer(u):
    return [[MUL[x][BAR[y]] for y in u] for x in u]

def update(P, u):
    B = outer(u)
    return [[x ^ y for x,y in zip(a,b)] for a,b in zip(P,B)]

def rank(P):
    A = [list(row) for row in P]
    r = 0
    for c in range(len(A[0])):
        j = next((i for i in range(r,len(A)) if A[i][c]), None)
        if j is None:
            continue
        A[j], A[r] = A[r], A[j]
        inv = BAR[A[r][c]]
        A[r] = [MUL[inv][x] for x in A[r]]
        for i in range(r+1,len(A)):
            mult = A[i][c]
            A[i] = [x ^ MUL[mult][y] for x,y in zip(A[i],A[r])]
        r += 1
    return r

def design(bits,r):
    """Three columns give updated ranks r-1, r and r+1 over F4."""
    n = len(bits)
    i,j = bits[:2]
    parity = 0
    if r == 1:
        parity = 1 ^ i
        u = [1, j ^ parity] + list(bits[2:])
        P = outer(u)
    else:
        e = 1 ^ (i & j)
        P = [[i,e],[e,j]]
        u = [1,{(0,0):2,(0,1):0,(1,0):1,(1,1):0}[(i,j)]]
        for bit in bits[2:r]:
            v = [(1 ^ bit) * x for x in u]
            P = [row + [x] for row,x in zip(P,v)] + [[BAR[x] for x in v]+[bit]]
            u.append(1 ^ bit)
        z = list(bits[r:])
        u += z
        N = outer(u)
        P = [row + N[k][r:] for k,row in enumerate(P)] + N[r:]
    column = [int(k == r) for k in range(n)]
    return P,(u,[0]*n,column),parity

def test_design(limit):
    cases = 0
    for n in range(2,limit+1):
        for r in range(1,n):
            prefixes = {}
            for bits in product(range(2),repeat=n):
                P,U,parity = design(bits,r)
                assert all(P[i][j] == BAR[P[j][i]] for i in range(n) for j in range(n))
                assert all(P[i][i] == (s ^ (parity if i<2 else 0)) for i,s in enumerate(bits))
                assert [rank(update(P,u)) for u in U] == [r-1,r,r+1]
                assert r == 1 or not parity
                for k in range(n):
                    # Before observing later bits the new data must already be fixed.
                    key = bits[:k+1]
                    datum = (tuple(P[k][:k]), tuple(x[k] for x in U), parity if k==1 else 0)
                    assert prefixes.setdefault(key,datum) == datum
                cases += 1
    print("Spin words with center-rank choices through size",limit,":",cases)
    return cases

def circulants():
    # Coordinates on even-weight V given by the images of 1,w under cyclic rotation.
    v = [0,3,6,5]
    def rotate(x):
        return ((x<<1) | (x>>2)) & 7
    def apply(c,x):
        y = 0
        for _ in range(3):
            if x & 1: y ^= c
            x >>= 1
            c = rotate(c)
        return y
    for parity in [0,1]:
        actions = []
        for c in range(8):
            if c.bit_count()%2 != parity: continue
            a = v.index(apply(c,v[1]))
            assert all(apply(c,v[x]) == v[MUL[a][x]] for x in range(4))
            actions.append(a)
        assert sorted(actions) == list(range(4))
    # All 16 maps on V arise from three even-weight sign rows summing to zero.
    maps = set()
    for i,j in product(v,repeat=2):
        def B(x):
            return sum((((x&y).bit_count()&1)<<h) for h,y in enumerate([i,j,i^j]))
        maps.add(tuple(B(x) for x in v))
    assert len(maps)==16
    for a in range(4):
        assert tuple(v[MUL[a][x]] for x in range(4)) in maps
    print("Both column parities give all four scalars. All 16 sign maps occur.")

def bitrank(rows):
    pivots = {}
    for row in rows:
        while row:
            i = row.bit_length()
            if i not in pivots:
                pivots[i] = row
                break
            row ^= pivots[i]
    return len(pivots)

def test_binary_spread():
    # N=2. For every common F4-Hermitian P, try all 256 binary
    # linear maps B:V^2 -> V, including maps not linear over F4.
    # In the basis (1,w) the alternating form is [[0,1],[1,0]].
    values = set()
    count = 0
    for a,b,t in product(range(2),range(2),range(4)):
        P = [[a,t],[BAR[t],b]]
        D = [sum(MUL[x][e]<<(2*j) for j,x in enumerate(row))
             for row in P for e in (1,2)]
        # D was formed as a list of columns using rows of P, so
        # it represents transpose(P) over F4, also Hermitian.
        J = lambda x: ((x&5)<<1) ^ ((x&10)>>1)
        form = [J(c) for c in D]
        assert all(((form[i]>>i)&1) == 0 for i in range(4))
        assert all(((form[i]>>j)&1) == ((form[j]>>i)&1)
                   for i in range(4) for j in range(4))
        sizes = set()
        for x,y in product(range(16),repeat=2):
            A = [h ^ ((x>>i)&1)*y ^ ((y>>i)&1)*x for i,h in enumerate(form)]
            d = 4-bitrank(A)
            assert d in (0,2,4)
            sizes.add(d)
            count += 1
        values |= set(product(sizes,repeat=2))
    assert values == set(product((0,2,4),repeat=2))
    print("Binary sign updates for two primes:",str(count)+". All nine dimension pairs occur.")

def test_rank_zero_one():
    # To obtain ranks zero and one, no nonresidue pair is necessary.
    for n in range(1,9):
        for s in product(range(2),repeat=n):
            a = [0]*n
            if not any(s): a[-1]=1
            P = outer(s)
            assert rank(update(P,s)) == 0 and rank(update(P,a)) == 1



def test_ray():
    # Work in V within F2^3, omitting the congruence part of Frobenius.
    V = (0,3,5,6)
    def dot(x,y):
        return (x & y).bit_count() & 1
    def H(R,y):
        return (y ^ (dot(R,y)*R)) if R else 0
    def local(R,h):
        a,b = (i for i in range(3) if i!=h)
        x,y = (R>>b)&1,(R>>a)&1
        return (x<<a) ^ (y<<b) ^ ((x^y)<<h)
    for R,h in product(V,range(3)):
        assert local(R,h) == H(R,7^(1<<h))
    # The corrected diagonal yields an alternating form for every triple.
    for a,b,c in product(V,repeat=3):
        R = a ^ b ^ c
        for y in V:
            val = H(R,y) ^ (a*dot(a,y)) ^ (b*dot(b,y)) ^ (c*dot(c,y))
            assert dot(y,val)==0
    cases = 0
    for n in range(1,9):
        for R in V[1:]:
            for active in product(range(2),repeat=n):
                columns = []
                for i,x in product(range(n),(3,5)):
                    col=0
                    if active[i]:
                        for j,bit in enumerate(active):
                            z = (H(R,x) if j==i else 0) ^ (bit*R*dot(R,x))
                            col |= V.index(z)<<(2*j)
                    columns.append(col)
                assert bitrank(columns) == 2*sum(active)
                cases += 1
    print("Local Kummer table: 12 cases. Sign triples: 64. Ray patterns:",cases)


if __name__ == "__main__":
    if not __debug__: raise SystemExit("Run with assertions enabled")
    circulants()
    test_design(8)

    test_binary_spread()
    test_rank_zero_one()
    test_ray()
