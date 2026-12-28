"""Check that deliberately corrupted certificate rows fail closed in memory."""
from check_sharp import verify
from pathlib import Path

def rejected(rows,why):
    try:
        verify(iter(rows))
    except ValueError as err:
        if why!=str(err):
            raise ArithmeticError('Unexpected reason: '+str(err)) from err
        print('REJECTED',why)
        return
    raise ArithmeticError('Accepted a corrupted tree')

def test():
    data=Path(__file__).with_name('coverage.txt').read_text().splitlines()
    cases=[(0,1,7,'invalid edge'),(1,slice(1,4),[0,0,0],'invalid exclusion'),
           (2,1,10**9,'height bound failed'),(3,1,10000,'short edge bound'),
           (3,2,1,'scale below target'),(3,slice(3,6),[0,0,0],'invalid plane'),
           (3,6,10**9,'map leaves tetrahedron'),(4,1,8,'apex must be A or B')]
    for typ,idx,v,why in cases:
        j=next(i for i,r in enumerate(data) if r.startswith(str(typ)+' '))
        line=list(map(int,data[j].split()))
        line[idx]=v
        rejected(data[:j]+[' '.join(map(str,line))]+data[j+1:],why)
    rejected(data[:-1],'missing node')
    rejected(data+['4 1'],'trailing input')
if __name__=='__main__':
    test()
