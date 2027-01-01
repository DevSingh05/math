"""Check the filtration of the five binary row spaces after a fiber change."""
from itertools import product
from random import Random

spaces = [(), (1,), (2,), (3,), (1,2)]


def basis(rows):
    piv = {}
    for x in rows:
        while x:
            j = x.bit_length()-1
            if j not in piv:
                piv[j] = x
                break
            x ^= piv[j]
    return tuple(piv.values())


def block(rows, choices):
    return tuple(sum(x << (2*j) for j in range(len(rows)) if a >> j & 1)
                 for a, t in zip(rows, choices) for x in t)


def compress(rows, choices):
    b = basis(block(rows, choices))
    return [basis(x >> (2*j) for x in b if x.bit_length() in (2*j+1, 2*j+2))
            for j in range(len(rows))]


def verify(rows, choices):
    result = compress(rows, choices)
    delta = sum(len(t)==2 for t in result)-sum(len(t)==2 for t in choices)
    drops = [choices.count((a,))-result.count((a,)) for a in (1,2,3)]
    assert sum(drops)==2*delta and all(0<=d<=delta for d in drops)
    return result


count = 0
for n in (1,2,3):
    for rows in product(range(1,2**n),repeat=n):
        if len(basis(rows)) != n:
            continue
        for choices in product(spaces,repeat=n):
            verify(rows, choices)
            count += 1
print(count, "invertible fiber and test comparisons through three copies")

rng = Random(716)
for _ in range(4000):
    n = rng.randrange(1,7)
    mixed = []
    separated = [[] for _ in range(n)]
    for site in range(8):
        rows = [1<<i for i in range(n)]
        if n>=2:
            for _ in range(5*n):
                a,b = rng.sample(range(n),2)
                rows[a] ^= rows[b]
        tests = tuple(rng.choice(spaces) for _ in range(n))
        filt = verify(rows,tests)
        # The four columns represent the constant and three input bits.
        loc = (site<<1)|1
        def evalrow(mask):
            return sum(loc << (4*i) for i in range(2*n) if mask>>i & 1)
        mixed.extend(evalrow(x) for x in block(rows,tests))
        for j in range(n):
            separated[j].extend(evalrow(x) for x in filt[j])
    assert len(basis(mixed))>=sum(len(basis(v)) for v in separated)
print("4000 mixed and separated degree-one rank comparisons passed")
