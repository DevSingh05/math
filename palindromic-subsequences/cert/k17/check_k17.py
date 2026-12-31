#!/usr/bin/env python3
# Checks the outputs k4.txt, k5.txt of bbk.c: witnesses are valid, values agree with plain enumeration for small n,
# and (k-1) m >= n-1 throughout.  Run from the k17 folder.
import sys,re
sys.path.insert(0,"..")
from lpslib import lps_dp
def minlps(K,n):
    best=[10**9]
    def rec(w,used):
        if len(w)==n: best[0]=min(best[0],lps_dp(w)); return
        for c in range(min(used+1,K)):
            ch="abcde"[c]
            if w and w[-1]==ch: continue
            rec(w+ch,max(used,c+1))
    rec("",0); return best[0]
for K,f,N in ((4,"k4.txt",13),(5,"k5.txt",12)):
    ref={}
    for l in open(f):
        mo=re.match(r"K=\d+ n=(\d+) m=(\d+) .*ex=([a-e]+)",l); ref[int(mo.group(1))]=(int(mo.group(2)),mo.group(3))
    for n in range(1,N+1): assert minlps(K,n)==ref[n][0],(K,n)
    for n,(m,w) in ref.items():
        assert len(w)==n and all(w[i]!=w[i+1] for i in range(n-1)) and lps_dp(w)==m and len(set(w))<=K and (K-1)*m>=n-1
    print("k=%d: search agrees with plain enumeration for n<=%d; witnesses valid; (k-1)m >= n-1 for all n<=%d"%(K,N,max(ref)))
