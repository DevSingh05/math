"""Exhaustive check of selector rank, equality on downsets and dual slope."""
from itertools import product
def profiles(n):
    for h in range(1<<n):
        yield h
def pop(x):
    return x.bit_count()
def pivots(mask,n):
    rows={}
    piv=0
    for mon in sorted(profiles(n),key=lambda k:(pop(k),k)):
        bit=1<<mon
        col=mask & sum(1<<i for i in profiles(n) if i&mon==mon)
        while col:
            lead=col.bit_length()
            if lead not in rows:
                rows[lead]=col;piv|=bit; break
            col ^= rows[lead]
    ranks=[sum((piv>>k)&1 for k in profiles(n) if pop(k)<=d) for d in range(n+1)]
    return piv,ranks
def run():
    small=[pivots(m,2)for m in range(16)]
    full=[pivots(m,4)[1] for m in range(65536)]
    eq=0;strict=0
    for x in range(65536):
        ids=[(x>>(4*y))&15 for y in range(4)]
        ds=[small[a][0] for a in ids]
        exact=ids==ds
        eq+=exact
        test=[0]*5
        for j in range(4):
            mask=sum(1<<i for i,row in enumerate(ds) if row>>j&1)
            rr=small[mask][1]
            for k in range(pop(j),5): test[k]+=rr[min(2,k-pop(j))]
        for d in range(5):
            assert full[x][d]>=test[d]
            if exact:assert full[x][d]==test[d]
            strict+=full[x][d]>test[d]
            assert full[x][d]-full[65535-x][3-d] == sum(1 for v in range(16) if pop(v)<=d)+pop(x)-16 if d<4 else full[x][d]==pop(x)
    print('Subset/degree tests',5*65536,'all-downset cases',5*eq,'strict cases',strict)
if __name__=='__main__':
    run()
