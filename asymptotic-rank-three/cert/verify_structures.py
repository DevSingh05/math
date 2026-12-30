"""Exact finite check of hypotheses (H1) and (H2) for the chain and star structures and all their faces.
Pure Python, exact integers.  Run: python3 -I verify_structures.py"""
import itertools, json
STRUCT={
 # letters 0,1,2,3 ; site partitions (x,y,z)
 'chain':( (0,1,2,3), ( [{0,1},{2},{3}], [{0},{1},{2,3}], [{0},{1,2},{3}] ) ),
 # letters a,b,c,e = 0,1,2,3
 'star': ( (0,1,2,3), ( [{0,3},{1},{2}], [{1,3},{0},{2}], [{2,3},{0},{1}] ) ),
}
def restrict(part,I): return [b&I for b in part if b&I]
def visible(S,part): return all((b<=S) or not (b&S) for b in part)
def blocks_generated(sets,I):
    cls={}
    for l in I: cls.setdefault(tuple(l in S for S in sets),set()).add(l)
    return len(cls)
def h1_weights(letters,parts,I):
    """integer sector weights with letter-sum 0 on I and >=1 off I (exhaustive search in a small box)"""
    sectors=[(i,frozenset(b)) for i,p in enumerate(parts) for b in p]
    sec_of={l:[k for k,(i,b) in enumerate(sectors) if l in b] for l in letters}
    for box in ((0,1),(-1,0,1),(-1,0,1,2)):
        for w in itertools.product(box,repeat=len(sectors)):
            if all((sum(w[k] for k in sec_of[l])==0) if l in I else (sum(w[k] for k in sec_of[l])>=1) for l in letters):
                return {('xyz'[i]+''.join(map(str,sorted(b)))):w[k] for k,(i,b) in enumerate(sectors)}
    return None
def h2_basis(parts,I):
    I=set(I); m=len(I)
    P=[restrict(p,I) for p in parts]; mi=[len(p) for p in P]
    cands=[]
    for r in range(1,m):
        for S in itertools.combinations(sorted(I),r):
            S=set(S); vis=tuple(visible(S,p) for p in P)
            if sum(vis)>=2: cands.append((S,vis))
    def dfs(seq):
        if len(seq)==m-1:
            cnt=[sum(v[i] for _,v in seq) for i in range(3)]
            return seq if all(cnt[i]==mi[i]-1 for i in range(3)) else None
        for S,v in cands:
            if blocks_generated([s for s,_ in seq]+[S],I)==len(seq)+2:
                r=dfs(seq+[(S,v)])
                if r: return r
        return None
    return dfs([]),mi
ok=True; out={}
for name,(letters,parts) in STRUCT.items():
    for r in range(1,len(letters)+1):
        for I in itertools.combinations(letters,r):
            w=h1_weights(letters,parts,set(I))
            b,mi=h2_basis(parts,I) if r>=2 else ([],[1,1,1])
            good=(w is not None) and (b is not None)
            ok&=good
            desc=[(''.join(map(str,sorted(S))),''.join('xyz'[i] for i in range(3) if v[i])) for S,v in (b or [])]
            # leading coefficients: gain = #triple + sum_i r_i p_i ; D_nG = sum theta_i (m_i-1) + theta_0 (m-1)
            out[f'{name}:{"".join(map(str,I))}']={'H1_weights':w,'H2_basis':desc,'m':r,'m_i':mi}
            print(name,I,'m_i',mi,'| H1',('ok' if w else 'FAIL'),'| H2 basis (set, sites seeing it):',desc if b is not None else 'FAIL')
print('ALL HYPOTHESES VERIFIED' if ok else 'SOME CHECK FAILED')
json.dump(out,open(__file__.replace('verify_structures.py','structures_cert.json'),'w'),indent=1)
