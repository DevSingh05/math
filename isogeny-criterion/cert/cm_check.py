#!/usr/bin/env python3
# For every class in the record table (least distinguishing prime >= 89), read the Weierstrass equations
# from Cremona's allcurves files and decide CM / non-CM exactly from the j-invariant.
# usage: python cm_check.py record_pairs.txt ALLCURVES_DIR   (downloads nothing; lists the files it needs)
import sys, os, re
from fractions import Fraction
CMJ = {0:-3, 1728:-4, -3375:-7, 8000:-8, -32768:-11, 54000:-12, 287496:-16, -884736:-19, -12288000:-27,
       16581375:-28, -884736000:-43, -147197952000:-67, -262537412640768000:-163}
def jinv(a):
    a1,a2,a3,a4,a6 = a
    b2=a1*a1+4*a2; b4=2*a4+a1*a3; b6=a3*a3+4*a6; b8=a1*a1*a6+4*a2*a6-a1*a3*a4+a2*a3*a3-a4*a4
    c4=b2*b2-24*b4; disc=-b2*b2*b8-8*b4**3-27*b6*b6+9*b2*b4*b6
    return Fraction(c4**3, disc)
recs=[l.split() for l in open(sys.argv[1]) if not l.startswith('#')]
need=set()
for r in recs:
    if int(r[2])>=89: need.add(r[0]); need.add(r[1])
def fname(N):
    lo=(N//10000)*10000
    return "allcurves.%s-%d"%("00000" if lo==0 else str(lo), lo+9999) if lo else "allcurves.00000-09999"
out={}
for lab in sorted(need, key=lambda s:int(re.match(r'\d+',s).group())):
    N=int(re.match(r'\d+',lab).group()); cl=lab[len(str(N)):]
    f=os.path.join(sys.argv[2], fname(N))
    if not os.path.exists(f): print("MISSING", f); continue
    for line in open(f):
        t=line.split()
        if t[0]==str(N) and t[1]==cl and t[2]=='1':
            a=[int(v) for v in t[3].strip('[]').split(',')]
            j=jinv(a)
            cm = CMJ.get(int(j)) if j.denominator==1 else None
            out[lab]=(a,j,cm)
            print("%-10s %-28s j=%s  %s"%(lab, str(a).replace(' ',''), j, ("CM, discriminant %d"%cm) if cm else "no CM"))
            break
    else: print("NOT FOUND", lab)
