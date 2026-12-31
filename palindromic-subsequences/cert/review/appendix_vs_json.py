#!/usr/bin/env python3
"""Referee check: the tables printed in Appendix A of REPORT.md equal the entries of cert_W.json, and the rates/values in Step 3 match."""
import json, re, sys
from fractions import Fraction as Q
rep = open(sys.argv[1]).read().split("## Appendix A")[1]
C = json.load(open(sys.argv[2]))
Z = {"A":0,"M":1,"B":2}
sid=None; rect=None; row=0; seen=0; bad=0; tabs={}
for line in rep.splitlines():
    mm = re.match(r"\*\*Staircase s(\d)\*\*: `lam = \((.*?)\)`, `mu = \((.*?)\)`, `P\(0,0\) = 22m \+ (\S+)`", line)
    if mm:
        sid = mm.group(1); st = C["stairs"][sid]
        lam=[Q(t.strip()) for t in mm.group(2).split(",")]; mu=[Q(t.strip()) for t in mm.group(3).split(",")]
        assert lam==[Q(v) for v in st["lam"]] and mu==[Q(v) for v in st["mu"]], "rates differ"
        assert Q(mm.group(4).rstrip("."))==Q(st["value_minus_22m"]), "value differs"
        continue
    mm = re.match(r"c\[([AMB]),([AMB])'\]", line)
    if mm: rect=(Z[mm.group(1)],Z[mm.group(2)]); row=0; tabs.setdefault(sid,set()).add(rect); continue
    if sid and rect and re.match(r"^\s+[-\d]", line):
        for col,t in enumerate(line.split()):
            key="%d,%d,%d,%d"%(rect[0],rect[1],row,col)
            if Q(t)!=Q(C["stairs"][sid]["c"][key]): bad+=1; print("DIFF",sid,key,t,C["stairs"][sid]["c"][key])
            seen+=1
        row+=1
tot=sum(len(st["c"]) for st in C["stairs"].values())
for sid,st in C["stairs"].items():
    assert tabs[sid]=={tuple(r) for r in st["rects"]}, "rectangles differ"
    per=[3,6,3]; assert len(st["c"])==sum(per[a]*per[b] for a,b in st["rects"])
print("appendix entries compared:",seen,"of",tot,"json entries; differences:",bad)
