"""Exact small instances of the interpolation and channel estimates."""
from fractions import Fraction as F
from itertools import product
from math import prod


def codebook(s, q, m, j):
    points = list(product(range(s), repeat=m))
    basis = [[prod(x**a for x, a in zip(z, i)) % s for z in points]
             for i in points if sum(i) <= j]
    for coefficients in product(range(q), repeat=len(basis)):
        if s == 2:
            ans = [0] * len(points)
            for coeff, term in zip(coefficients, basis):
                for t, bit in enumerate(term):
                    if bit:
                        ans[t] ^= coeff
        else:
            ans = [sum(a*b for a,b in zip(coefficients,col)) % s
                   for col in zip(*basis)]
        yield tuple(ans)


def tv_stats(s, q, m, j, p):
    n = s**m
    book = list(codebook(s, q, m, j))
    expected = [n*p] + [n*(1-p)/(q-1)] * (q-1)
    den = expected[-1].denominator
    target = [int(x*den) for x in expected]
    assert all(x*den == y for x,y in zip(expected, target))
    uncovered = set(product(range(q), repeat=n))
    peaks = []
    while uncovered:
        center = next(iter(uncovered))
        best = 2*n*den
        for row in book:
            if s == 2:
                word = tuple(x^y for x,y in zip(center,row))
            else:
                word = tuple((x+y)%s for x,y in zip(center,row))
            uncovered.remove(word)
            best = min(best, sum(abs(den*word.count(a) - target[a]) for a in range(q)))
        peaks.append(best)
    return F(max(peaks),2*n*den), F(sum(peaks),2*n*den*len(peaks))


def tail(s, m, d):
    return F(sum(sum(x)>d for x in product(range(s),repeat=m)),s**m)


def transfer(s, q, w):
    count = 0
    ambient = 0
    for p in [F(0), F(1,5), F(2,3), F(1)]:
        stats = {(m,d): tv_stats(s,q,m,d,p)
                 for m in range(1,w+1) for d in range((s-1)*m+1)}
        ambient += sum(q**(s**m) for m,j in stats)
        for (r,j),(worst,_) in stats.items():
            for t in range(1,r):
                m = r-t
                for b in range(min(j,(s-1)*t)+1):
                    local = stats[m,min(j-b,m*(s-1))][1]
                    assert worst <= local + tail(s,m,j) + tail(s,t,b)
                    count += 1
    print('transfer',s,q,w,'inequalities',count,'ambient cases',ambient)


def posterior(s,q,m,j,p):
    """Compute exact conditional posterior moments at the zero codeword."""
    n = s**m
    book = list(codebook(s,q,m,j))
    atom = [p] + [(1-p)/(q-1)]*(q-1)
    all_masks = range(1<<(n-1))
    a = {}
    for mask in all_masks:
        idx = [i for i in range(1,n) if mask & (1<<(i-1))]
        mean = [F(0)]*q
        square = F(0)
        for y in product(range(q),repeat=len(idx)):
            prob = prod((atom[v] for v in y), start=F(1))
            if prob:
                hist = [F(0)]*q
                for x in book:
                    hist[x[0]] += prod(atom[int(x[i]!=v)] for i,v in zip(idx,y))
                post = [v/sum(hist) for v in hist]
                mean = [u+prob*v for u,v in zip(mean,post)]
                square += prob*sum(v*v for v in post)
        assert square == mean[0] and len(set(mean[1:])) == 1
        a[mask] = (q*mean[0]-1)/(q-1)
        assert 0 <= a[mask] <= 1
    full = (1<<(n-1))-1
    size = s**(m-1)
    subsets = [(1<<(size-1))-1]
    subsets += [full^(1<<(i-1)) for i in range(1,size)]
    for t in [F(1,4), F(2,3), F(1)]:
        weights = {m: t**m.bit_count()*(1-t)**(n-1-m.bit_count()) for m in all_masks}
        total = sum(weights[b]*a[b] for b in all_masks)
        restricted = [sum(weights[b]*a[b&v] for b in all_masks) for v in subsets]
        assert total*(1-total) <= sum(total-r for r in restricted)
    print('posterior',s,q,m,j,str(p),'retention masks',len(a))


if __name__ == '__main__':
    transfer(2,2,4)
    transfer(2,4,3)
    transfer(3,3,2)
    for args in [(2,4,2,1),(2,2,3,1),(3,3,1,1)]:
        for p in (F(0), F(1,7), F(4,5)):
            posterior(*args,p)


def mixed_channel():
    """Check the retained-channel entropy reduction by distribution equality."""
    # One ternary repetition block of length three, with binary prefix observations.
    rows = list(product(range(3),repeat=3))
    case_count = 0
    for p in (F(0), F(1,7), F(3,5), F(4,5)):
        mass = (1-p)/5
        theta = p+2*mass
        p_i = p/theta
        for previous in product(range(2),repeat=3):
            prefix_mass = prod(theta if z==0 else 1-theta for z in previous)
            for y in rows:
                joint = sum(prod(p if (z==0 and x==symbol) else mass
                                 for z,symbol in zip(previous,y))
                            for x in range(3))/3
                retained = sum(prod((p_i if x==value else (1-p_i)/2) if z==0 else F(1,3)
                                    for z,value in zip(previous,y))
                               for x in range(3))/3
                assert joint == retained*prefix_mass
                case_count += 1
    print('mixed alphabet',case_count,'exact joint masses')


if __name__ == '__main__':
    mixed_channel()
