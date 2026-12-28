"""Turn coverage.txt into proof terms checked by Lean's kernel.

The generator is untrusted. Every terminal arithmetic claim is proved
by kernel reduction and every bisection is justified in the theorem term.
"""
import argparse
from itertools import permutations, count
from pathlib import Path

def par(x):
    return str(x) if x >= 0 else '('+str(x)+')'

class Tree:
    def __init__(self, rows, depth=0):
        if depth > 75:
            raise ValueError('depth budget exceeded')
        row = [int(x) for x in next(rows).split()]
        if not row or not 0 <= row[0] <= 4 or len(row) != (3,4,3,18,2)[row[0]]:
            raise ValueError('malformed record')
        if row[0]==4 and row[1]!=1: raise ValueError('only the B-apex panel is supported')
        self.row = row
        if row[0] == 0:
            _,i,j = row
            if not (0 <= i < j < 6):
                raise ValueError('invalid split')
            self.l, self.r = Tree(rows,depth+1), Tree(rows,depth+1)
            self.size = self.l.size + self.r.size
        else:
            self.size = 1

    def proof(self):
        if self.row[0] == 0:
            _,i,j = self.row
            return f'(.fork {i} {j}\n{self.l.proof()}\n{self.r.proof()})'
        return '(' + '?ETGL'[self.row[0]] + ' ' + ' '.join(map(par,self.row[1:])) + ')'

def roots(rows):
    for p in permutations(range(5)):
        if p[0] == 0 or p[0] == 4 and p[1] == 0:
            reverse = ','.join(str(p.index(i)) for i in range(5))
            for j in range(5):
                yield f'(root ![{reverse}] {j})', Tree(rows)
    if next(rows,None) is not None:
        raise ValueError('trailing data')

def write(name, data):
    path = Path(name+'.lean')
    if path.exists():
        if path.read_text() != data:
            raise ValueError(f'{path} already exists with different contents')
        return
    with path.open('x') as f:
        f.write(data)

def make(args):
    trees = list(roots(iter(Path('coverage.txt').read_text().splitlines())))
    if args.sample:
        trees = trees[:5]
    pre = ('namespace Tetra.Far.Fast\nset_option maxHeartbeats 5000000\n'
           'set_option maxRecDepth 8192\n')
    blocks, spine = [], []
    ids = count()
    def emit(t, cell, code):
        if t.size > args.chunk:
            _,i,j = t.row
            left = emit(t.l,f'(split {cell} {i} {j})',code)
            right = emit(t.r,f'(split {cell} {j} {i})',code)
            res = f'glue {cell} {i} {j} {left} {right} (by decide +kernel)'
        else:
            name = 'w'+str(next(ids))
            code.append(f'def {name} : Proof := {t.proof()}')
            res = f'sound {cell} {name} (by decide +kernel)'
        label = 'k'+str(next(ids))
        code.append(f'theorem {label} : Valid {cell} := {res}')
        return label
    def branch(t,cell):
        if t.size <= args.batch:
            if not blocks or blocks[-1][0]+t.size > args.batch:
                blocks.append([0,[]])
            blocks[-1][0] += t.size
            return emit(t,cell,blocks[-1][1])
        _,i,j = t.row
        left = branch(t.l,f'(split {cell} {i} {j})')
        right = branch(t.r,f'(split {cell} {j} {i})')
        label = 'k'+str(next(ids))
        spine.append(f'theorem {label} : Valid {cell} := glue {cell} {i} {j} {left} {right} (by decide +kernel)')
        return label
    tops = [branch(t,cell) for cell,t in trees]
    prefix = 'KernelPilot' if args.sample else 'KernelPart'
    names = []
    for i,(n,code) in enumerate(blocks):
        name = prefix+str(i).zfill(3)
        data = 'import KernelTree\n'+pre+f'-- {n} terminal cells.\n'+'\n'.join(code)+'\nend Tetra.Far.Fast\n'
        write(name,data)
        names.append(name)
    statement = '(roots.take 5)' if args.sample else 'roots'
    final = 'KernelDemo' if args.sample else 'KernelCert'
    theorem = 'sample_valid' if args.sample else 'roots_valid'
    data = ''.join('import '+name+'\n' for name in names)+pre+'\n'.join(spine)+'\nend Tetra.Far.Fast\n'
    data += ('namespace Tetra.Far\nopen Fast\nset_option maxHeartbeats 10000000\n'
             'set_option maxRecDepth 8192\n')
    chain = 'by\n  have H0 := nilRoot\n'
    for i,name in enumerate(reversed(tops)):
        chain += f'  have H{i+1} := consRoot {name} H{i}\n'
    chain += f'  exact H{len(tops)}'
    data += f'theorem {theorem} : ∀ s ∈ {statement}, Valid s :=\n  {chain}\n#print axioms {theorem}\nend Tetra.Far\n'
    write(final,data)
    print(f'{len(trees)} roots, {sum(t.size for _,t in trees)} leaves, {len(names)} batches',flush=True)
    return names,final


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.set_defaults(sample=False,chunk=35,batch=1350)
    make(p.parse_args())
