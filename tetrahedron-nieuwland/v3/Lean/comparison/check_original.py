"""Optional comparison against two hash-pinned public definition files.
The main theorem needs neither network access nor third-party geometry code.
"""
from pathlib import Path
import subprocess,os,hashlib,argparse,urllib.request,shutil
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('--objects',type=Path,required=True)
p.add_argument('--packages',type=Path,default=Path('.lake/packages'))
p.add_argument('--out',type=Path,required=True)
p.add_argument('--definitions',type=Path,help='directory containing the two pinned source files instead of fetching them')
a=p.parse_args()
pin='6e5b9fbf5f24845b10e50ae981332e99f04acc06'
hashes={'Polyhedra':'eed30a1dff56e977937d848e0065ff4ef00dfe381dc64911c433732a10b9c0da',
        'Rupertness':'f79a6cfb116e0d26a1f57e18f3c324756faf6c7abdf7918eb4e7595e8f86ba9f'}
base='https://raw.githubusercontent.com/bence-hervay/nopert-nieuwland-lean/'+pin+'/Definitions/'
dest=a.out.resolve()
if not (a.objects/'SharpStability.olean').is_file():p.error('build SharpStability first')
dest.mkdir(exist_ok=False,parents=True)
(dest/'Definitions').mkdir()
env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[dest,a.objects.resolve(),*sorted(a.packages.resolve().glob('*/.lake/build/lib/lean'))])))
for name,sha in hashes.items():
    filename=name+'.lean'
    if a.definitions:
        data=(a.definitions/filename).read_bytes()
    else:
        with urllib.request.urlopen(base+filename,timeout=30) as r:data=r.read()
    if hashlib.sha256(data).hexdigest()!=sha:raise ValueError('Unexpected upstream source for '+filename)
    (dest/'Definitions'/filename).write_bytes(data)
    print('Matched',sha,filename,flush=True)
shutil.copyfile(Path(__file__).with_name('Original.lean'),dest/'Original.lean')
for n in ['Definitions/Polyhedra','Definitions/Rupertness','Original']:
    q=subprocess.run(['lean','+leanprover/lean4:v4.37.0','-j1',n+'.lean','-o',n+'.olean'],
        cwd=dest,env=env,text=True,capture_output=True)
    log=q.stdout+q.stderr
    print(log,end='')
    if q.returncode or 'error:' in log or 'warning:' in log:raise RuntimeError(n)
    if n=='Original':
        for label in ['same_fit','same_number','four_vertex_conjecture','original_sharp']:
            if f"'Original.{label}' depends on axioms: [propext, Classical.choice, Quot.sound]" not in log:
                raise RuntimeError('Check axiom report')
print('PASS  Direct check with the two unmodified upstream definition files.')
