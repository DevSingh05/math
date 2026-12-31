#!/usr/bin/env python3
# Referee: lengths 84..NMAX.  Upper bound: LPS of the authors' word U_n recomputed by the referee's words_check (words_check.out).
# Lower bound: two.c refutes T = LPS(U_n) - 1 using the referee's own table (mtab_ref.txt, extended as the run proceeds).
import subprocess, sys, time, re
NMAX=int(sys.argv[1]); P=2; tab="mtab_ref.txt"
U={int(l.split()[0]):int(l.split()[1]) for l in open("words_check.out")}
m={int(l.split()[0]):int(l.split()[1]) for l in open(tab)}
n=max(m)+1
while n<=NMAX:
    T=U[n]-1; t0=time.time()
    ps=[subprocess.Popen(["./two",str(n),str(T),"1",tab,"0","14",str(P),str(r)],stdout=subprocess.PIPE,text=True) for r in range(P)]
    outs=[q.communicate()[0] for q in ps]; c=0; nd=0
    for o in outs:
        mo=re.search(r"count=(\d+) nodes=(\d+)",o); c+=int(mo.group(1)); nd+=int(mo.group(2))
    if c: print(f"n={n}: {c} words with LPS<={T} FOUND",flush=True); break
    m[n]=U[n]; open(tab,"a").write(f"{n} {U[n]}\n")
    print(f"n={n} m={U[n]} (no word with LPS<={T}; nodes={nd}; {time.time()-t0:.1f}s) m(n-30)+22={m[n-30]+22}",flush=True); n+=1
