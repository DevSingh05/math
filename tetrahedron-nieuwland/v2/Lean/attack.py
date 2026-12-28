"""Adversarial tests on isolated copies. Never writes into the source tree."""
import argparse, subprocess, re, os
from pathlib import Path
p=argparse.ArgumentParser()
p.add_argument('--objects',type=Path,required=True,help='directory with an Audit build')
p.add_argument('--packages',type=Path,default=Path('.lake/packages'))
p.add_argument('--out',type=Path,required=True,help='new directory for deliberately invalid copies')
args=p.parse_args()
src=Path(__file__).resolve().parent
out=args.out.resolve()
obj=args.objects.resolve()
if not (obj/'Audit.olean').is_file():p.error('build Audit first')
out.mkdir(exist_ok=False,parents=True)
env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[obj,*sorted(args.packages.resolve().glob('*/.lake/build/lib/lean'))])))
def run(name,text,expect):
    f=out/(name+'.lean')
    with f.open('x') as h:h.write(text)
    proc=subprocess.run(['lean','+leanprover/lean4:v4.37.0','-j1',f.name],cwd=out,capture_output=True,env=env,text=True)
    log=proc.stdout+proc.stderr
    (out/(name+'.log')).write_text(log)
    if expect is None:
        if proc.returncode or 'sorryAx' in log:raise RuntimeError(log[-1000:])
    elif not proc.returncode or not re.search(expect,log,re.I) or 'unknown module' in log.lower():
        raise RuntimeError(name+' did not fail for the intended reason. '+log[-1200:])
    print('PASS',name, 'accepted' if expect is None else 'rejected',flush=True)
control='''import Audit
open Tetra Tetra.Sanity
example : nieuwland regular = 2*Real.sqrt 3 - Real.sqrt 6 := minimum_attained
example : Transit regular IndependentCheck.below := IndependentCheck.exact_boundary.1
'''
run('Unchanged',control,None)
for label,old,new in [('LargerClaim','sqrt 6 :=','sqrt 6 + 1/100000 :='),
                      ('NextDecimal','IndependentCheck.below','IndependentCheck.above'),
                      ('WrongTetrahedron','nieuwland regular','nieuwland right')]:
    run(label,control.replace(old,new),'type mismatch|has type')
a=(src/'Audit.lean').read_text()
run('BrokenProjection',a.replace('(v 0, v 1)','(v 0, v 0)'),'rfl|type mismatch')
run('BoundaryContact',a.replace('interior (xy','(xy'),'rfl|type mismatch')
s=(src/'KernelPart000.lean').read_text().split("def w2 :")[0]+"end Tetra.Far.Fast\n"
for name,old,bad in [('ZeroPlane','(-15583) 15528 97550','0 0 0'),('Underpriced','0 181344','0 181343'),('ImpossibleLength','0 181344','10001 181344')]:
    if old not in s:raise ValueError(name)
    run(name,s.replace(old,bad,1),'decide.*false|is false|reduced to false|failed to reduce')
s=(src/'Lower.lean').read_text()
if '/20' not in s:raise ValueError('missing denominator')
run('Overclaim',s.replace('/20','/19',1),'type mismatch|has type')
