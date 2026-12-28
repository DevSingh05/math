"""Compare the expanded cosine coefficients against the pair lists."""
import ast
from pathlib import Path

folder=Path(__file__).resolve().parent
def table(source,name):
    values=source.split(name+'=',1)[1].split(';',1)[0]
    return ast.literal_eval(values.replace('{','[').replace('}',']'))

def expand(w,terms):
    b=[w*10**7]+[0]*72
    for i,j,c in terms:
        b[0]-=c
        b[i]+=c
        b[j]+=c
        b[i+j]-=c
    assert sum(b)==w*10**7
    return b

def scaled(triples,k):
    return [(i,j,c*k) for i,j,c in triples]

def main():
    if not __debug__:raise RuntimeError('Assertions are needed')
    f=(folder/'TightForward.cpp').read_text()
    b=(folder/'FineReverse.cpp').read_text()
    c1=table(f,'c1[][3]')
    c3=table(f,'c3[][3]')
    old=table(f,'coeff[][3]')
    beta=table(b,'beta[4][73]')
    assert list(map(lambda x:sum(c for i,j,c in x),[c1,c3,old]))==[99665,4743,7461]
    rows=[
        expand(1331,scaled(c1+[(36,36,136)],100000)),
        expand(758,scaled(old,758*21)+[(9,9,2567*100000)]),
        expand(1054,scaled(c3,100000)),
        expand(569,scaled(old,569*17))]
    assert len(beta)==4
    for x,y in zip(rows,beta):
        assert x==y+[0]*(73-len(y))
        print('coefficient sum',sum(x),'absolute sum',sum(map(abs,x)))
if __name__=='__main__':main()
