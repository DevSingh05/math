"""Recompute every lag and every step-d row for two finite sign words."""
from pathlib import Path
import json
import sys

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def best(row):
    s=hi=lo=0
    for x in row:
        s+=x
        hi=max(hi,s)
        lo=min(lo,s)
    return hi-lo


def test(text):
    assert set(text)==set("+-")
    a=[1 if v=='+' else -1 for v in text]
    n=len(a)-1
    x=[b*v for b in a[n-1::-1] for v in a]
    y=[b*v for b in a[:-1] for v in a]
    def corr(w):
        # One bit per sign. A differing pair contributes -1.
        mask=sum(1<<i for i,x in enumerate(w) if x<0)
        return [len(w)-s-2*((mask^(mask>>s))&((1<<(len(w)-s))-1)).bit_count()
                for s in range(len(w))]
    cx=corr(x)
    assert cx==corr(y)
    assert x[n-1::n][:n]==[1]*n
    assert y[::n+2][:n]==[1]*n
    rowx=[best(x[i::n]) for i in range(n)]
    rowy=[best(y[i::n]) for i in range(n)]
    assert max(rowx)>=n and max(rowy)<n
    print(n,len(x),max(rowx),max(rowy),rowy.index(max(rowy)))
    return dict(d=n,seed=text,first=rowx,second=rowy,correlations=cx)


SEEDS = ['+--+--+++----+---', '+++--++-------+--+-+---++----+++-', '+---+++-----++++--+-+-++-+++-+-++--+++++++--++---++++-++---++++--', '+++----++------+++--+++---+++++++-+--+++--+--+-+-+--++++++--++++-+-+--+-+++---++-+++++--+-+-++--+-+++-++---+--+++++----+-++-+--+-']

if __name__=='__main__':
    data=[test(s) for s in SEEDS]
    if len(sys.argv)>1:
        Path(sys.argv[1]).write_text(json.dumps(data))
