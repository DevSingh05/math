"""Break individual leaf inputs. These tests do not change the certificate."""
from check_far import verify
from pathlib import Path
def rejected(rows,name):
    try: verify(iter(rows))
    except ValueError as exc:
        print("REJECTED",name,str(exc))
        return
    raise AssertionError("Unexpected acceptance: "+name)
def test():
    source=Path(__file__).with_name('coverage.txt')
    data=source.read_text().splitlines()
    def mutate(typ,name,change):
        j=next(i for i,v in enumerate(data) if v.startswith(str(typ)+' '))
        t=list(map(int,data[j].split()))
        change(t)
        rejected(data[:j]+[' '.join(map(str,t))],name)
    for typ,k,v,name in [(0,1,7,'edge number'),(1,slice(1,4),[0,0,0],'exclusion'),(2,1,10**9,'height'),(3,1,10001,'shortest edge'),(3,2,1,'threshold'),(3,slice(3,6),[0,0,0],'normal'),(3,6,10**9,'barycentric image')]:
        mutate(typ,name,lambda t:t.__setitem__(k,v))
    rejected(data[:-1],'missing final leaf')
    rejected(data+['1 0 0 0'],'extra data')
if __name__=='__main__':test()
