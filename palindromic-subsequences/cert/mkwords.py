#!/usr/bin/env python3
# Builds words_36_1325.txt: for every n in [36,1325] an explicit word U_n avoiding 000,111 obtained by pumping a
# minimizer of length n0 in [36,65] (n = n0+30k), together with its LPS.
import json,sys
from lpslib import lps
from pump import m, ok
from pump2 import apply2
rec={}
for f in ("recipes_36_50.json","recipes_51_65.json"):
    for k,v in json.load(open(f)).items():
        w,(ia,ib,it,T)=v; rec[int(k)]=(w,ia,ib,[(it,T)])
rec[40]=('1101101101101101100101100100100100100100', 0, 22, [(13, '101100')])
rec[44]=('11011011011011010110110010100100100100100100', 0, 25, [(18, '101100')])
assert sorted(rec)==list(range(36,66))
json.dump({str(k):[v[0],v[1],v[2],v[3]] for k,v in rec.items()},open("recipes_all.json","w"),indent=0)
bad=[]; out=open("words_36_1325.txt","w")
for n in range(36,1326):
    k=(n-36)//30; n0=n-30*k
    w,ia,ib,mids=rec[n0]; v=apply2(w,ia,ib,mids,k) if k else w
    assert len(v)==n and ok(v)
    L=lps(v); pred=m[n0]+22*k
    if L!=pred: bad.append((n,L,pred))
    out.write(f"{n} {L} {pred} {v}\n")
out.close()
print("words written; lengths where LPS != m(n0)+22k:",bad[:20],len(bad))
