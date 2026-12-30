"""Test the examples of Rows and Layers using physical positions."""
from itertools import product
from pathlib import Path
import sys
import json

if not __debug__:
    raise RuntimeError("Enable assertions to run the checks.")


def residue_sums(word, d):
    return [sum(word[r::d]) for r in range(d)]


def witness(d, target):
    word = [1, 1, 1, -1, 1, -1, -1, -1]
    q = len(word)
    r = max(range(d), key=lambda j: abs(sum(word[j::d])))
    assert sum(word[r::d]) != 0
    block = []
    multipliers = []
    for i in range(d):
        value = sum(word[(r - q*i) % d::d])
        sign = 1 if value >= 0 else -1
        block.extend(sign * x for x in word)
        multipliers.append(sign)
    first = block[r::d]
    assert len(first) == q and sum(first) > 0
    run = block * (4 * target)
    both = [-x for x in run] + run
    length = q * 4 * target
    scores = [sum(both[r+d*k:r+d*(k+length):d]) for k in range(length+1)]
    assert scores[0] == -scores[-1] and scores[-1] >= 4*target
    assert all(abs(a-b) <= 2 for a, b in zip(scores, scores[1:]))
    selected = [max(i for i,v in enumerate(scores) if v == h)
                for h in range(2*target, 4*target + 1, 2)]
    for i, j in zip(selected, selected[1:]):
        assert j > i and scores[j] == scores[i]+2
        assert min(scores[i+1:j+1]) > scores[i]
    return dict(r=r, length=length, signs=multipliers, row=first,
                scores=scores, selected=selected)


def reserve():
    count = 0
    for q in range(1, 7):
        for w in product([-1, 1], repeat=q):
            pair = w + tuple(-x for x in w)
            for d in range(q+1, 8*q+1):
                assert residue_sums(pair,d)[q] == -w[0]
                count += 1
    print(count, "nonvanishing pair checks")
    base = [1,1,1,-1,1,-1,-1,-1]
    for tail in product([-1,1], repeat=7):
        a = [1,-1]+[v for t in tail for v in (t,-t)]
        w = [s*x for s in a for x in base]
        if all(any(residue_sums(w,d)) for d in range(len(base)+1,len(w)+1)):
            print("extension", ''.join('+' if v==1 else '-' for v in a))
            print("steps 9 through",len(w),"have a nonzero residue sum")
            break
    else:
        print("no extension in this restricted family")


def rates():
    matrix = [[27,21,15,9], [21,27,9,15], [15,9,27,21], [9,15,21,27]]
    u = [5,3,3,1]
    for n in range(1,81):
        u = [sum(a*b for a,b in zip(row,u)) for row in matrix]
        assert u == [3*72**n + s*24**n + t*12**n
                     for s,t in [(1,1),(1,-1),(-1,1),(-1,-1)]]
        assert (72**n-24**n)//2**(3*n) == 9**n-3**n
        if n%2:
            assert (9**n-3**n)%4 == 2
        before = {2**i for i in range(n,2*n)}
        after = {2**i for i in range(n+1,2*(n+1))}
        assert before-after == {2**n} and after-before == {4**n,2*4**n}
    print("80 levels of the length example and the exact repayment identity")


if __name__ == '__main__':
    cases = {f'{d}-{m}':witness(d,m) for d in range(2,9) for m in range(1,13)}
    print(len(cases),"cases",sum(len(c['scores']) for c in cases.values()),
          "scores",sum(len(c['selected']) for c in cases.values()),"selected starts")
    rates()
    reserve()
    if len(sys.argv)>1:
        Path(sys.argv[1]).write_text(json.dumps(cases))
