"""One finite witness for 32 simultaneous target chains in Rows, Theorem 5.

Run with Python 3 and assertions enabled. The same signing, with identical
window length, is used for every step. Sites are numbered from zero.
The physical word is held in memory. Each CSV record can be checked using
only the short list of tile choices and the 32-letter seed.
"""
from pathlib import Path
import csv
import hashlib
import sys

if not __debug__:
    raise RuntimeError("Run without -O.")

seed = "+----++++++++++++++-+-----------"
w = [1 if s=="+" else -1 for s in seed]
Q = len(w)
assert Q == 32 and sum(w) == 0
assert w[5:9] == [1]*4
M = 32
length = 4*M*Q
choices = [1]
ranges = {}
for d in range(1, M+1):
    # Make disjoint sections with starts aligned to multiples of d.
    choices.extend([1]*(-len(choices) % d))
    site = Q*len(choices)
    r = max(range(d), key=lambda i: abs(sum(w[i::d])))
    if sum(w[r::d]) == 0:
        assert d == 1
        # Each complete tile sums to zero. The two end tiles face
        # opposite ways, restoring the difference of two prefixes.
        choices.extend([1]*(4*M*d)+[-1])
        ranges[d] = (site, Q)
    else:
        section = [1 if sum(w[(r-i*Q)%d::d]) >= 0 else -1 for i in range(d)]
        half = section*(4*M)
        choices.extend([-s for s in half]+half)
        ranges[d] = (site+r, length)

word = bytearray(1 if s*x>0 else 0 for s in choices for x in w)
print("physical sites",len(word),"window length",length)
print("sha256 of the 0/1 bytes",hashlib.sha256(word).hexdigest())
rows = []
for d,(start, advances) in ranges.items():
    assert start+d*(advances+length-1)<len(word)
    row=word[start:start+d*(advances+length):d]
    assert len(row)==advances+length
    heights=[0]
    for sign in row:
        heights.append(heights[-1]+2*sign-1)
    scores=[heights[i+length]-heights[i] for i in range(advances+1)]
    assert scores[0]<=0 and max(scores)>=4*d
    stop=next(i for i,y in enumerate(scores) if y>=4*d)
    last={v:i for i,v in enumerate(scores[:stop+1])}
    selected=[last[y] for y in range(2*d,4*d+1,2)]
    assert len(selected)==d+1
    for i,j in zip(selected,selected[1:]):
        assert i<j and scores[j]==scores[i]+2 and min(scores[i+1:j+1])>scores[i]
    for rank,i in enumerate(selected):
        a=start+d*i
        # Read a fresh slice of the full physical signing, without using the
        # row prefix sums used for discovery.
        actual=word[a:a+d*length:d]
        assert len(actual)==length and 2*sum(actual)-length==2*d+2*rank
        rows.append((d,rank,a,length,a+(length-1)*d,2*d+2*rank))
print("steps 1 through 32, marked starts",len(rows),"strict gains",len(rows)-M)
if len(sys.argv)>1:
    with Path(sys.argv[1]).open('x', newline='') as fout:
        writer=csv.writer(fout, lineterminator='\n')
        writer.writerow(['step','mark_zero_based','start_zero_based','length','last_site','score'])
        writer.writerows(rows)
