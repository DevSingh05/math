import sys,itertools,json
from lpslib import lps
from pump import runs3, ok, m
def apply2(w,ia,ib,mids,k):
    ins=[(ia,w[ia:ia+3]*(4*k)),(ib,w[ib:ib+3]*(4*k))]+[(p,T*k) for p,T in mids]
    ins.sort(key=lambda z:z[0]); out=[];prev=0
    for pos,s in ins: out.append(w[prev:pos]); out.append(s); prev=pos
    out.append(w[prev:]); return "".join(out)
def search(n0,KT=4,mode=1):
    ws=[l.strip() for l in open(f"mins/min_{n0}.txt")]
    T6=["".join(t) for t in itertools.product("01",repeat=6) if "000" not in "".join(t) and "111" not in "".join(t)]
    T3=["".join(t) for t in itertools.product("01",repeat=3) if "".join(t) not in("000","111")]
    for w in ws:
        ra=runs3(w,2); rb=runs3(w,1)
        for (ia,_) in ra:
            for (ib,_) in rb:
                if mode==1:
                    cands=([[(it,T)] for it in range(len(w)+1) for T in T6])
                else:
                    cands=([[(p,T),(q,U)] for p in range(len(w)+1) for q in range(p+1,len(w)+1) for T in T3 for U in T3])
                for mids in cands:
                    good=True
                    for k in range(1,KT+1):
                        v=apply2(w,ia,ib,mids,k)
                        if not ok(v) or lps(v)!=m[n0]+22*k: good=False;break
                    if good: return (w,ia,ib,mids)
    return None
if __name__=="__main__":
    n0=int(sys.argv[1]); mode=int(sys.argv[2])
    print(n0,mode,search(n0,mode=mode),flush=True)
