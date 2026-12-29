"""Finite tests of the grouped greedy argument over the binary field."""
from random import Random

def insert(pivots, x):
    while x:
        j = x.bit_length()-1
        if j not in pivots:
            pivots[j] = x
            return 1
        x ^= pivots[j]
    return 0

def greedy(m, B, D, order):
    n = 2**m
    times = {x: [m+1,m+1] for x in order}
    for j in range(m,-1,-1):
        col = [sum(1<<s for s in range(n) if s.bit_count() <= j and s & x == s)
               for x in range(n)]
        pair, single = {}, {}
        for x, mask in B.items():
            insert(pair,(col[x] if mask&1 else 0) ^ (col[x]<<n if mask&2 else 0))
        for x in D:
            insert(pair,col[x])
            insert(pair,col[x]<<n)
            insert(single,col[x])
        fixed = len(pair)
        for x in order:
            count = insert(pair,col[x]) + insert(pair,col[x]<<n)
            scalar = insert(single,col[x])
            assert count <= 2*scalar
            for k in range(count): times[x][k] = j
        if 2*j < m: assert len(pair)-fixed <= len(order)
    for t1,t2 in times.values(): assert 0 <= t1 <= t2 <= m
    return times

def trial(m, gen):
    n = 2**m
    sites = list(range(n))
    gen.shuffle(sites)
    l,r = sorted((gen.randrange(n+1),gen.randrange(n+1)))
    B = {x:gen.randint(1,3) for x in sites[:l]}
    D = set(sites[l:r])
    labels = {x:(gen.randrange(4),gen.randint(-3,3)) for x in sites[r:]}
    scores = [gen.randint(-8,8) for _ in range(m)]
    def rank_order():
        def key(x):
            level, bias = labels[x]
            return level, -(bias+sum(v for j,v in enumerate(scores) if (x>>j)&1)),x
        return greedy(m,B,D,sorted(labels,key=key))
    first = rank_order()
    for i in range(m):
        v = scores[i]
        scores[i] = -9 if v>0 else 9
        alt = rank_order()
        scores[i] = v
        assert all(abs(first[x][q]-alt[x][q]) <= 1 for x in labels for q in [0,1])
    return m*len(labels)*2

gen = Random(8395)
total = sum(trial(m,gen) for m in range(2,7) for _ in range(100))
print('500 random systems,',total,'one-input threshold comparisons passed')
