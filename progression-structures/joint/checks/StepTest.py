"""Decide boundedness at one step for a growing primitive substitution.
See Towers.pdf. Rules and codes are dictionaries with single-character keys.
"""
from collections import defaultdict
import json
import sys


def language(rules, codes):
    letters = set(rules)
    if not letters or set(codes) != letters:
        raise ValueError("Use the same nonempty alphabet in both dictionaries.")
    for a in letters:
        if len(a)!=1 or not rules[a] or not set(rules[a])<=letters:
            raise ValueError("Replacements should be nonempty words on the alphabet.")
        if not codes[a] or not set(codes[a])<={"+","-"}:
            raise ValueError("Use nonempty sign codes.")
    # Positivity of some power, using the primitive exponent bound.
    spans = {a:{a} for a in letters}
    for _ in range((len(letters)-1)**2+1):
        spans = {a:set().union(*(spans[c] for c in rules[a])) for a in letters}
        if all(s==letters for s in spans.values()):
            break
    else:
        raise ValueError("Requires a primitive rule.")
    if max(map(len,rules.values()))<2:
        raise ValueError("Requires a growing rule.")
    seen = letters.copy()
    while True:
        more = seen.copy()
        for w in seen:
            v = "".join(rules[a] for a in w)
            more.update(v[j:j+k] for j in range(len(v)) for k in (1,2,3))
        if more == seen:
            return sorted(w for w in seen if len(w)==3)
        seen = more


def tile(w,d):
    z = [0]*d
    for i,a in enumerate(w):
        z[i%d] += 1 if a=="+" else -1
    return len(w),z


def advance(rules,tiles,d):
    out = {}
    for a,w in rules.items():
        n,z = 0,[0]*d
        for c in w:
            length,sums = tiles[c]
            for j,s in enumerate(sums):
                z[(n+j)%d] += s
            n += length
        out[a] = n,z
    return out


def potentials(triples,tiles,d):
    edges = defaultdict(list)
    for a,i,b in triples:
        n,sums = tiles[i]
        for j,inc in enumerate(sums):
            v,w = (a,i,j),(i,b,(j-n)%d)
            edges[v].append((w,inc))
            edges[w].append((v,-inc))
    val = {}
    for start in edges:
        if start in val:
            continue
        val[start],todo = 0,[start]
        while todo:
            v = todo.pop()
            for w,inc in edges[v]:
                value = val[v]+inc
                if w not in val:
                    val[w]=value
                    todo.append(w)
                elif val[w]!=value:
                    return None
    return val


def decide(rules,codes,d):
    if type(d) is not int or d<1:
        raise ValueError("Choose a positive integer step.")
    triples = language(rules,codes)
    tiles = {a:tile(w,d) for a,w in codes.items()}
    level,seen = 0,{}
    while True:
        lengths = [tiles[a][0] for a in sorted(tiles)]
        if min(lengths)>=d:
            key = tuple(n%d for n in lengths)
            if key in seen:
                period = level-seen[key]
                break
            seen[key]=level
        tiles = advance(rules,tiles,d)
        level += 1
    r = len(triples)*d
    limit = level+period*r
    while True:
        val = potentials(triples,tiles,d)
        if val is not None or level==limit:
            result = dict(step=d,bounded=val is not None,level=level,period=period,edges=r)
            if val is not None:
                # Two partial sampled tiles and one difference of potentials.
                largest = max(n for n,_ in tiles.values())
                result["upper_bound"]=2*((largest+d-1)//d)+max(val.values())-min(val.values())
            return result
        for _ in range(period):
            tiles=advance(rules,tiles,d)
            level+=1


def examples():
    rules,codes = {"a":"ab","b":"ba"},{"a":"+","b":"-"}
    for d in range(1,19):
        assert decide(rules,codes,d)["bounded"] == (d & (d-1)==0)
    for d in range(1,13):
        assert decide({"a":"aa"},{"a":"+-"},d)["bounded"] == (d%2==1)
    print("18 binary substitution checks and 12 alternating word checks passed.")
    variable = {"A":"AAAABCC","B":"AAABBBCC","C":"AAABBCCCC"}
    coding = {"A":"+-","B":"-+","C":"+-"}
    for d in (1,2,3,4):
        row=decide(variable,coding,d)
        print("Three-letter example",row)
        if d<=2:
            assert row["bounded"]==(d==1)
    count=0
    for rr,cc in [(rules,codes),(variable,coding),({"a":"ab","b":"a"},{"a":"+--","b":"+"})]:
        for d in range(1,14):
            raw = cc.copy()
            tiles = {a:tile(w,d) for a,w in cc.items()}
            for _ in range(4):
                tiles=advance(rr,tiles,d)
                raw={a:"".join(raw[c] for c in w) for a,w in rr.items()}
                for a,w in raw.items():
                    assert tile(w,d)==tiles[a]
                    count+=1
    print(count,"tile updates checked against direct concatenation.")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    if len(sys.argv)==1:
        examples()
    elif len(sys.argv)<3:
        raise SystemExit("Use python3 StepTest.py rules.json STEP [STEP ...]")
    else:
        with open(sys.argv[1],encoding="utf-8") as inp:
            spec=json.load(inp)
        for step in sys.argv[2:]:
            print(json.dumps(decide(spec["rules"],spec["codes"],int(step))))
