# MathOverflow 473997: finite sanity check of the lattice L(T) used in the counterexample.
# For random finite rooted trees T it builds L(T) = {0} + {(n, F): F a nonempty set of nodes
# of depth n}, with (m, G) <= (n, F) iff n <= m and every depth-n ancestor of G lies in F, and
# checks by brute force that
#   1. L(T) is a lattice, with the join and meet formulas of the README;
#   2. every meet-irreducible element other than the top is (n, B) with at most one node of
#      depth n missing from B.
# In a finite lattice every ideal is principal, so 2 is the finite form of the claim that
# every meet-irreducible ideal misses at most one node of its top level.
# The infinite statement rests on the written proof; this only guards against slips.
import itertools, random

def build(parent):                       # parent[i] < i, node 0 is the root
    n = len(parent) + 1
    par = [None] + list(parent)
    depth = [0] * n
    for i in range(1, n): depth[i] = depth[par[i]] + 1
    def anc(x, d):
        while depth[x] > d: x = par[x]
        return x
    levels = {}
    for x in range(n): levels.setdefault(depth[x], []).append(x)
    elems = [None]
    for d, nodes in levels.items():
        for r in range(1, len(nodes) + 1):
            for F in itertools.combinations(nodes, r): elems.append((d, frozenset(F)))
    def le(a, b):
        if a is None: return True
        if b is None: return False
        (m, G), (k, F) = a, b
        return k <= m and all(anc(x, k) in F for x in G)
    return elems, le, anc, levels

def check(parent):
    elems, le, anc, levels = build(parent)
    up = {a: [b for b in elems if le(a, b)] for a in elems}
    dn = {a: [b for b in elems if le(b, a)] for a in elems}
    meet = {}
    for a in elems:
        for b in elems:
            ub = [c for c in up[a] if le(b, c)]
            j = [c for c in ub if all(le(c, d) for d in ub)]
            lb = [c for c in dn[a] if le(c, b)]
            m = [c for c in lb if all(le(d, c) for d in lb)]
            assert len(j) == 1 and len(m) == 1, "not a lattice"
            if a is not None and b is not None:              # formulas from the README
                (n1, F), (n2, G) = (a, b) if a[0] <= b[0] else (b, a)
                assert j[0] == (n1, F | frozenset(anc(x, n1) for x in G))
                G0 = frozenset(x for x in G if anc(x, n1) in F)
                assert m[0] == ((n2, G0) if G0 else None)
            meet[a, b] = m[0]
    top = (0, frozenset([0])); count = 0
    for a in elems:
        if a is None or a == top: continue
        above = [b for b in up[a] if b != a]
        if any(meet[b, c] == a for b in above for c in above): continue
        count += 1                                           # a is meet-irreducible
        assert len(levels[a[0]]) - len(a[1]) <= 1, ("claim 2 fails", parent, a)
    return len(elems), count

random.seed(7); total = 0
for trial in range(300):
    size = random.randint(2, 9)
    parent = [random.randint(0, i) for i in range(size - 1)]
    if max(len(v) for v in build(parent)[3].values()) > 5: continue
    total += 1; check(parent)
print(f"{total} random trees: lattice axioms, join/meet formulas and claim 2 all hold")
