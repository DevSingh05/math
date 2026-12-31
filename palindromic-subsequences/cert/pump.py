# Search for "pumping recipes": from a minimizer w of length n0, insert P^(4k) in an a-type run, Q^(4k) in a b-type run
# and T^k (|T|=6) somewhere, such that LPS(result) = m(n0)+22k.
import sys,random,json
from lpslib import lps
m={}
for l in open("m_table.txt"):
    a,b=l.split()[:2]; m[int(a)]=int(b)
ROT=["100110","001101","011010","110100","101001","010011"]
def runs3(w,ones):
    """one start position per maximal period-3 run (length>=6) whose period has `ones` ones"""
    res=[];i=0;n=len(w)
    while i+6<=n:
        if w[i:i+3]==w[i+3:i+6] and w[i:i+3].count('1')==ones:
            j=i+6
            while j<n and w[j]==w[j-3]: j+=1
            res.append((i,j-i)); i=j-2
        else: i+=1
    return res
def apply(w,rec,k):
    (ia,ib,it,T)=rec
    ins=sorted([(ia,w[ia:ia+3]*(4*k)),(ib,w[ib:ib+3]*(4*k)),(it,T*k)],key=lambda z:z[0])
    out=[];prev=0
    for pos,s in ins: out.append(w[prev:pos]); out.append(s); prev=pos
    out.append(w[prev:]); return "".join(out)
def ok(w): return "000" not in w and "111" not in w
def search(n0,maxw=40,KT=4):
    ws=[l.strip() for l in open(f"mins/min_{n0}.txt")]
    # prefer words with long runs
    def score(w): 
        ra=runs3(w,2); rb=runs3(w,1); return -(max([L for _,L in ra],default=0)+max([L for _,L in rb],default=0))
    ws.sort(key=score); found=[]
    for w in ws[:maxw]:
        ra=runs3(w,2); rb=runs3(w,1)
        if not ra or not rb: continue
        for (ia,_) in ra:
            for (ib,_) in rb:
                for it in range(len(w)+1):
                    for T in ROT:
                        rec=(ia,ib,it,T); good=True
                        for k in range(1,KT+1):
                            v=apply(w,rec,k)
                            if not ok(v) or lps(v)!=m[n0]+22*k: good=False;break
                        if good: found.append((w,rec))
                        if len(found)>=3: return found
    return found
if __name__=="__main__":
    lo,hi=int(sys.argv[1]),int(sys.argv[2]); res={}
    for n0 in range(lo,hi+1):
        f=search(n0)
        print(n0,m[n0],len(f),f[0] if f else None,flush=True)
        if f: res[n0]=f[0]
    json.dump({str(k):[v[0],list(v[1])] for k,v in res.items()},open(f"recipes_{lo}_{hi}.json","w"))
