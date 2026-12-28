"""Build the local import closure in an empty directory. Needs built mathlib."""
import argparse,hashlib,json,os,re,subprocess,time
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor,wait,FIRST_COMPLETED
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('--packages',type=Path,default=Path('.lake/packages'))
p.add_argument('--out',type=Path,required=True)
p.add_argument('--jobs',type=int,default=4)
p.add_argument('--root',default='SharpStability')
a=p.parse_args()
src=Path(__file__).resolve().parent
pkgs=a.packages.resolve()
if not (pkgs/'mathlib/.lake/build/lib/lean/Mathlib').is_dir():p.error('expected a built mathlib in --packages')
out=a.out.resolve()
out.mkdir(exist_ok=False,parents=True)
env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[out,*sorted(pkgs.glob('*/.lake/build/lib/lean'))])))
deps={}
def add(n):
    if n in deps:return
    text=(src/(n+'.lean')).read_text()
    hits=re.findall(r'(?m)^import ([a-zA-Z0-9_.]+)',text)
    deps[n]=[x for x in hits if x.split('.')[0] not in ('Mathlib','Std','Lean','Init')]
    for x in deps[n]:add(x)
add(a.root)
def compile_one(n):
    start=time.monotonic()
    cmd=['lean','+leanprover/lean4:v4.37.0','-j1','-R',str(src),str(src/(n+'.lean')),'-o',str(out/(n+'.olean'))]
    r=subprocess.run(cmd,cwd=out,env=env,capture_output=True,text=True)
    log=r.stdout+r.stderr
    (out/(n+'.log')).write_text(log)
    if r.returncode or 'sorryAx' in log or 'declaration uses `sorry`' in log or '_native.native_decide' in log:
        print(log[-2800:],flush=True)
        raise RuntimeError(n)
    return time.monotonic()-start
done={};pending=set(deps);active={}
with ThreadPoolExecutor(max_workers=a.jobs) as pool:
    while pending or active:
        ready=sorted((n for n in pending if all(x in done for x in deps[n])),key=lambda n:(n.startswith('KernelPart'),n))
        for n in ready[:max(0,a.jobs-len(active))]:
            pending.remove(n);active[pool.submit(compile_one,n)]=n
        if not active:raise RuntimeError('cyclic dependencies')
        for f in wait(active,return_when=FIRST_COMPLETED).done:
            n=active.pop(f)
            done[n]=round(f.result(),2)
            print(f'{len(done)}/{len(deps)} {n} {done[n]} s',flush=True)
(out/'sources.json').write_text(json.dumps({n:hashlib.sha256((src/(n+'.lean')).read_bytes()).hexdigest() for n in done},indent=2))
print((out/(a.root+'.log')).read_text())
