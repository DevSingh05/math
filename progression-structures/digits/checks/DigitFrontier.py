"""Exact minima for 32 signs. Words are stored with a 1 for each minus."""
from fractions import Fraction
from collections import Counter, deque

N = 32


def syndrome_basis():
    basis = [0]*N
    for mask in range(N):
        if mask.bit_count() > 2:
            continue
        row = sum(1 << i for i in range(N) if (mask & i) == mask)
        while row:
            pos = row.bit_length()-1
            if not basis[pos]:
                basis[pos] = row
                break
            row ^= basis[pos]
        assert row
    assert sum(map(bool,basis)) == 16
    def residue(row):
        for pos in reversed(range(N)):
            if (row >> pos) & 1:
                row ^= basis[pos]
        return row
    return [residue(1 << i) for i in range(N)]


def distances(cost):
    q = deque([0])
    table = {0: 0}
    while q:
        r = q.popleft()
        for a in cost:
            s = r ^ a
            if s not in table:
                table[s] = table[r]+1
                q.append(s)
    assert len(table) == 65536
    return table


def solve():
    cost = syndrome_basis()
    table = distances(cost)
    print('Distance distribution in the quotient',sorted(Counter(table.values()).items()))
    # Search both signs by symmetry. The all-plus initial bit is fixed.
    # Any word at least as good as the starting cap has squared ratio <= 9.
    best = [Fraction(9)]*(max(table.values())+1)
    counts = [0]*len(best)
    examples = [None]*len(best)
    # States store the positive and negative maxima of sums ending here.
    rows = [[(0,0)]*N for _ in range(N)]
    for d in range(1,N):
        rows[0][d]=(1,0)
    def visit(n,word,r,num,den):
        if n==N:
            t=table[r]
            if num*best[t].denominator<=den*best[t].numerator:
                z=Fraction(num,den)
                if z<best[t] or not counts[t]:
                    best[t]=z
                    counts[t]=0
                    examples[t]=word
                counts[t]+=2
            return
        for sign in (-1,1):
            p,q=num,den
            for d in range(1,n+1):
                a,b=rows[n-d][d]
                a,b=max(a+sign,0),max(b-sign,0)
                rows[n][d]=(a,b)
                w=max(a,b)**2
                if w*q>p*d:
                    p,q=w,d
                if p>9*q:
                    break
            else:
                for d in range(n+1,N):
                    rows[n][d]=(int(sign==1),int(sign==-1))
                if sign==1:
                    visit(n+1,word,r,p,q)
                else:
                    visit(n+1,word | (1<<n),r^cost[n],p,q)
    visit(1,0,0,1,1)
    assert all(counts)
    print('Distance, minimum squared ratio, number of minimizers, example')
    for i,(f,c,e) in enumerate(zip(best,counts,examples)):
        print(i,f,c,f'{e:08x}')


if __name__ == '__main__':
    solve()
