"""Exact verifier for the large-distortion tetrahedron certificate.

Usage: python3 check_sharp.py [path-to-coverage.txt]
Standard library. Recomputes every cell, with an independent barycentric
formulation that needs no eigenvectors, floating-point values or adjugates.
"""
from collections import Counter
from itertools import combinations, permutations
from pathlib import Path
import sys

V = ((1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1))
E = tuple(combinations(range(4), 2))
UNIT = 2500 * 2**75
H = 100000


def require(condition, msg):
    if not condition:
        raise ValueError(msg)


def dot(x, y):
    return x[0]*y[0] + x[1]*y[1] + x[2]*y[2]


def cross(x, y):
    a, b, c = x
    d, e, f = y
    return b*f - c*e, c*d - a*f, a*e - b*d


def vec(x):
    """Zero-sum coordinates of 4*x in the reference vertex frame."""
    return tuple(dot(x, v) for v in V)


def form(a, b):
    """Coefficients of twice the inner product for zero-sum a, b."""
    return tuple(-a[i]*b[j] - b[i]*a[j] for i, j in E)


def evaluate(coeff, gaps):
    """Evaluate a linear expression on the six squared lengths."""
    l, m, n, p, q, r = coeff
    a, b, c, d, e = gaps
    return l*UNIT + m*(UNIT-a) + n*(UNIT-b) + p*(UNIT-c) + q*(UNIT-d) + r*(UNIT-e)


def verify_map(cell, base, price, n, entries):
    require(0 <= base <= 10000 and price > 0 and 160000*(1014612*10000+51731*(10000-base))**2 <= price*10**20,'scale below target')
    for vertex in cell:
        for i in range(5):
            require(base**2*UNIT <= (UNIT-vertex[i])*10000**2,'short edge bound')
    images = tuple(entries[i:i+3] for i in range(0, 12, 3))
    rows = [tuple(1000 + dot(image, v) for v in V) for image in images]
    require(all(min(row) >= 0 and sum(row) == 4000 for row in rows), 'map leaves tetrahedron')
    # Two independent vectors in the certified plane.
    p = cross(n, (1, 0, 0) if n[1] or n[2] else (0, 1, 0))
    q = cross(n, p)
    require(dot(q, q) > 0, 'invalid plane')
    a, b = vec(p), vec(q)
    def image(z):
        return tuple(sum(t*k for t, k in zip(z, col)) for col in zip(*rows))
    c, d = image(a), image(b)
    def diff(x, y, u, v):
        # 4000^2 * price/160000 = 100 * price
        return tuple(i-100*price*j for i, j in zip(form(x, y), form(u, v)))
    f, g, h = diff(c, c, a, a), diff(c, d, a, b), diff(d, d, b, b)
    for x in cell:
        u, v, w = evaluate(f, x), evaluate(g, x), evaluate(h, x)
        require(u > 0 and u*w > v*v, 'failed positivity on plane')


def check_height(x, y, t):
    # Tangent bound on squared height, with t/H replacing x-y in
    # the tangent to -s^2. Compare with 36/625 after clearing denominators.
    v = 3*UNIT*H*H - 2*(x+y)*H*H - 2*(x-y)*t*H + t*t*UNIT
    return 625*v < 4*36*UNIT*H*H


def check_local(cell, apex):
    """The closed local patch in Section 6 of PROOF.md."""
    require(apex in (0,1),'apex must be A or B')
    # Long edges are AB and the two other edges through the chosen apex.
    spokes=(2*apex,2*apex+1)
    base=(2-2*apex,3-2*apex,4)
    # A *fixed* base coordinate dominates the entire simplex.
    largest=max(base,key=lambda i:sum(x[i] for x in cell))
    for x in cell:
        require(max(x)==x[largest],'fixed shortest edge')
        require(100*max(x[i] for i in spokes)<=UNIT,'long spoke')
        require(100*(x[largest]-min(x[i] for i in base))<=UNIT,'base spread')
        require(699276*UNIT<=1000000*x[largest]<=719275*UNIT,'base minimum')


def roots():
    for perm in permutations(range(5)):
        if not (perm[0] == 0 or (perm[0] == 4 and perm[1] == 0)):
            continue
        def vertex(j, radius):
            return tuple(radius if i in perm[:j] else 0 for i in range(5))
        for k in range(1, 6):
            yield tuple(vertex(j, 99*UNIT//2500) for j in range(1,k+1)) + tuple(
                vertex(j, UNIT) for j in range(k,6))


def verify(stream):
    stats = Counter()
    depth_max = 0
    def visit(cell, depth):
        nonlocal depth_max
        require(depth <= 75, 'tree too deep')
        depth_max = max(depth_max, depth)
        line = next(stream, '').split()
        require(bool(line), 'missing node')
        code, *args = map(int, line)
        stats[code] += 1
        require(0 <= code <= 4 and len(args) == (2,3,2,17,1)[code], 'invalid record')
        if code == 0:
            i, j = args
            require(0 <= i < j < 6, 'invalid edge')
            sums = tuple(u+v for u, v in zip(cell[i], cell[j]))
            require(all(x%2 == 0 for x in sums), 'nonintegral midpoint')
            mid = tuple(z//2 for z in sums)
            for k in (i, j):
                visit(cell[:k]+(mid,)+cell[k+1:], depth+1)
        elif code == 1:
            coeff = form(vec(args), vec(args))
            require(all(evaluate(coeff, x) < 0 for x in cell), 'invalid exclusion')
        elif code == 2:
            u, v = args
            for a,b,c,d,e in cell:
                require(check_height(a,c,u) and check_height(b,d,v), 'height bound failed')
        elif code == 4:
            check_local(cell,args[0])
        else:
            verify_map(cell, args[0],args[1],args[2:5], args[5:])
    count = 0
    for root in roots():
        count += 1
        visit(root, 0)
    require(count == 150, 'root count mismatch')
    require(not any(line.strip() for line in stream), 'trailing input')
    return stats, depth_max


if __name__ == '__main__':
    if len(sys.argv)>2:raise SystemExit("Usage: python3 check_sharp.py [path-to-coverage.txt]")
    path = Path(sys.argv[1]) if len(sys.argv) == 2 else Path(__file__).with_name('coverage.txt')
    with path.open(encoding='ascii') as file:
        stats, depth = verify(file)
    print(f'PASS   150 roots, {stats[0]+150} leaves, {stats[0]} splits, {stats[1]} exclusions, '
          f'{stats[2]} height reductions, {stats[3]} affine maps, {stats[4]} local patches, depth {depth}')
