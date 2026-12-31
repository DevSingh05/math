#!/usr/bin/env python3
# Referee's driver: rebuilds m(1..NMAX) from nothing with two.c.
# For each n: T runs upward from m(n-1) (m(n) >= m(n-1) because a prefix of a triple-free word is triple-free); the first T
# with count > 0 is m(n), and that count is the number of minimisers with a fixed end letter.  The table passed to the
# search contains only values established earlier in this same run.  usage: drive.py NMAX USEM CHECK out.txt [P]
import subprocess, sys, time, re
NMAX=int(sys.argv[1]); USEM=sys.argv[2]; CHECK=sys.argv[3]; out=sys.argv[4]; P=int(sys.argv[5]) if len(sys.argv)>5 else 1
tab=out+".mtab"; open(tab,"w").close(); m={0:0}; f=open(out,"w")
for n in range(1,NMAX+1):
    T=max(m[n-1],1) if n>1 else 1
    if n==1: T=0
    t0=time.time(); tot=0
    while True:
        par = P if n>=60 else 1
        ps=[subprocess.Popen(["./two",str(n),str(T),USEM,tab,CHECK]+(["12",str(par),str(r)] if par>1 else []),stdout=subprocess.PIPE,text=True) for r in range(par)]
        outs=[q.communicate()[0] for q in ps]; c=0; nd=0; ex="-"; best=-1
        for o in outs:
            mo=re.search(r"count=(\d+) nodes=(\d+) best=(-?\d+) ex=(\S+)",o); c+=int(mo.group(1)); nd+=int(mo.group(2))
            if int(mo.group(1))>0: ex=mo.group(4); best=int(mo.group(3))
        tot+=nd
        if c>0: break
        T+=1
    assert best==T
    m[n]=T; open(tab,"a").write(f"{n} {T}\n")
    line=f"n={n} m={T} minimisers={c} violates34={'yes' if 4*T<3*(n-2) else 'no'} nodes={tot} sec={time.time()-t0:.1f} ex={ex}"
    print(line,flush=True); f.write(line+"\n"); f.flush()
