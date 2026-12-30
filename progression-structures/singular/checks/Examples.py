"""Exact scores on a zero-entropy signing with singular continuous spectrum.

Use the construction of Section 'An example with singular continuous spectrum'
with beta = 1/3. Starting sites are numbered from zero.
"""
if not __debug__:
    raise RuntimeError('Run Python with assertions enabled.')

w = [1]
for j in range(4):
    q = len(w)
    h = j+1
    while h**3 < q:
        h += j+1
    unit = w*(2*h)
    w = unit + [-x for x in unit]
    print("length",len(w),"copies per half",2*h)
assert len(w)==36864
for i,sign in enumerate(w):
    assert sign == 1 - 2*((i//2+i//16+i//384+i//18432) % 2)

def maximum(d):
    # Visit every residue. The largest distance between two prefix sums
    # equals the maximal absolute score on the finite residue row.
    best = 0
    for a in range(d):
        height = lo = hi = 0
        for x in w[a::d]:
            height += x
            hi = max(hi,height)
            lo = min(lo,height)
        best=max(best,hi-lo)
    return best

for d,l,end,sigma,top in [(23,768,9358,-1,298),(50,384,8456,1,208),(100,192,7304,-1,104)]:
    a=end%d
    assert end+(l-1)*d<len(w)
    starts=list(range(a,end+1,d))
    y=[sigma*sum(w[t:t+l*d:d]) for t in starts]
    assert y[-1]==top==maximum(d)
    for i,t in enumerate(starts[:-1]):
        assert y[i+1]-y[i]==sigma*(w[t+l*d]-w[t])
    levels=range(y[0],top+1,2)
    take=[max(i for i,v in enumerate(y) if v==u) for u in levels]
    assert take==sorted(set(take))
    assert all(all(t>y[i] for t in y[i+1:]) for i in take)
    print("step",d,"terms",l,"direction",sigma,"fixed residue",a)
    print("scores",y)
    print("selected",[starts[i] for i in take])
    print("number selected",len(take),"maximum",top)
