#!/usr/bin/env python3
# Refutation-only extension of the exact table: for n > 83, the upper bound m(n) <= m*(n) comes from the explicit word in
# words_36_1325.txt (LPS recomputed here); bb refutes T = m*(n)-1 exhaustively, giving m(n) = m*(n).
import subprocess,sys,re,time
from lpslib import lps
mfile=sys.argv[1]; nmax=int(sys.argv[2]); P=int(sys.argv[3]); DEADLINE=time.time()+float(sys.argv[4])
m={}
for l in open(mfile):
    a,b=l.split()[:2]; m[int(a)]=int(b)
words={}
for l in open("words_36_1325.txt"):
    n,L,pred,w=l.split(); words[int(n)]=w
n=max(m)+1
while n<=nmax:
    w=words[n]; assert len(w)==n and "000" not in w and "111" not in w
    ub=lps(w); T=ub-1; t0=time.time()
    ps=[subprocess.Popen(["./bbw",str(n),str(T),mfile,"14",str(P),str(r)],stdout=subprocess.PIPE,text=True) for r in range(P)]
    while any(p.poll() is None for p in ps):
        if time.time()>DEADLINE:
            for p in ps: p.kill()
            print(f"time limit reached during n={n}",flush=True); sys.exit(0)
        time.sleep(0.5)
    outs=[p.communicate()[0] for p in ps]; cnt=0;nodes=0
    for o in outs:
        mm=re.search(r"count=(\d+) nodes=(\d+)",o); cnt+=int(mm.group(1)); nodes+=int(mm.group(2))
    if cnt!=0:
        print(f"n={n}: words with LPS<={T} EXIST (count={cnt}); prediction fails",flush=True); break
    m[n]=ub
    with open(mfile,"a") as f: f.write(f"{n} {ub}\n")
    print(f"n={n} m={ub} (= m({n-30})+22: {ub==m[n-30]+22}) refute_nodes={nodes} sec={time.time()-t0:.1f} slack4={4*ub-3*(n-2)}",flush=True)
    n+=1
