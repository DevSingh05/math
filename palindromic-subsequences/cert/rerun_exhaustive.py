#!/usr/bin/env python3
"""Rebuilds the table m(1..NMAX) from scratch.
For each n: the witness word in witness_1_83.txt gives m(n) <= M (LPS recomputed here), and an exhaustive branch-and-bound
run (C program given as argv[2]: ./bb or ./bbw) shows that no word of length n avoiding 000,111 has LPS <= M-1.
The bound table used by the search contains only values already established for smaller n.
usage: python3 rerun_exhaustive.py NMAX ./bb|./bbw P        (P parallel processes for n >= 60)"""
import subprocess,sys,re,time,os,tempfile
from lpslib import lps
NMAX=int(sys.argv[1]); prog=sys.argv[2]; P=int(sys.argv[3])
wit={}
for l in open("witness_1_83.txt"):
    n,mm,w=l.split()[:3]; wit[int(n)]=w
tab=os.path.join(tempfile.mkdtemp(prefix="mtab_",dir="."),"m.txt"); open(tab,"w").close()
m={}; t00=time.time()
for n in range(1,NMAX+1):
    w=wit[n]; assert len(w)==n and "000" not in w and "111" not in w
    M=lps(w); T=M-1; t0=time.time()
    par=P if n>=60 else 1
    if prog.endswith("bbw"):
        cmds=[[prog,str(n),str(T),tab]+(["14",str(par),str(r)] if par>1 else []) for r in range(par)]
    else:
        cmds=[[prog,str(n),str(T),tab,"0"]+(["14",str(par),str(r)] if par>1 else []) for r in range(par)]
    ps=[subprocess.Popen(c,stdout=subprocess.PIPE,text=True) for c in cmds]
    outs=[p.communicate()[0] for p in ps]; cnt=0; nodes=0
    for o in outs:
        mo=re.search(r"count=(\d+) nodes=(\d+)",o); cnt+=int(mo.group(1)); nodes+=int(mo.group(2))
    assert cnt==0,(n,T,cnt)
    m[n]=M
    with open(tab,"a") as f: f.write(f"{n} {M}\n")
    print(f"n={n} m(n)={M} [no word with LPS<={T}: {nodes} nodes, {time.time()-t0:.1f}s] 4m-3(n-2)={4*M-3*(n-2)}",flush=True)
ref={int(l.split()[0]):int(l.split()[1]) for l in open("m_exact_1_83.txt")}
assert all(m[n]==ref[n] for n in m)
print(f"table m(1..{NMAX}) rebuilt with {prog}; agrees with m_exact_1_83.txt; total {time.time()-t00:.0f}s")
