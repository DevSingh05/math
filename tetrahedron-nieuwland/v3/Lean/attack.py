"""Negative controls. All alterations go into a fresh folder, never into a source or build."""
from pathlib import Path
import re,sys,os,argparse,subprocess
arg=argparse.ArgumentParser(description=__doc__)
arg.add_argument('--objects',required=True,type=Path)
arg.add_argument('--out',required=True,type=Path)
arg.add_argument('--packages',type=Path,default=Path('.lake/packages'))
arg.add_argument('--phase',choices=['components','endpoints','all'],default='all')
a=arg.parse_args()
src=Path(__file__).resolve().parent
obj=a.objects.resolve()
out=a.out.resolve()
env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[obj,*sorted(a.packages.resolve().glob('*/.lake/build/lib/lean'))])))
out.mkdir(exist_ok=False,parents=True)
def trial(name,code,negative=False):
    fn=out/(name+'.lean')
    fn.write_text(code)
    p=subprocess.run(['lean','+leanprover/lean4:v4.37.0','-j1',fn.name],cwd=out,env=env,text=True,capture_output=True)
    s=p.stdout+p.stderr
    fn.with_suffix('.log').write_text(s)
    if not negative:
        if p.returncode or 'sorryAx' in s: raise RuntimeError((name,s[:450]))
    else:
        if p.returncode!=1 or not re.search(r'\.lean:\d+:\d+: error',s) or re.search('time.?out|unknown module|unknown package|unknown identifier|unexpected token|invalid import|unknown constant|does not exist|invalid field',s,re.I):
            raise RuntimeError((name,s[:480]))
    print('PASS',name,'rejected' if negative else 'accepted',flush=True)

def change(name,code,before,after):
    assert before in code
    trial(name,code.replace(before,after,1),True)
def load(n):return (src/(n+'.lean')).read_text()

if a.phase in ('components','all'):
    leaf=load('KernelPart000').split('def w2 :')[0]+'end Tetra.Far.Fast\n'
    trial('OriginalLeaf',leaf)
    change('ZeroNormal',leaf,'(-15583) 15542 97548','0 0 0')
    change('LowPrice',leaf,'0 181934','0 181933')
    change('WrongBase',leaf,'0 181934','10001 181934')
    change('VertexOutside',leaf,' 600 (-600)',' 6000 (-600)')
    change('WrongSimplex',leaf,leaf[leaf.index('(G '):leaf.index('\ntheorem k1')],'(L 1)')
    change('FakeSplit',leaf,' 0 4) 1 4) :=',' 0 4) 1 1) :=')
    masks=load('SpikeCoverage').split('theorem bitset')[0]+'end Tetra.Spike.Cover\n'
    trial('CompleteMask',masks)
    change('MissingSupport',masks,'bitmap allCases','bitmap (allCases.drop 3)')
    change('OvertightSecant',load('RightTable'),'340613,24219925','340614,24219925')
    change('RoundedBelow',load('SharpNumber'),'0.05173011231861822684','0.05173011231861822685')
    change('WrongCubic',load('SharpFormula'),'36*H^2','35*H^2')
    # Use a perturbed mixed entry in a fresh copy of the integer-to-real check.
    sample=load('SpikeSample')
    bad=load('SpikeGrid').split('def intData (A : Net Int) : Six Cub :=')[1].split('def invariants')[0]
    sample=sample.replace('theorem dataReal', 'def mixedData (A : Net Int) : Six Cub :='+bad+'\ntheorem dataReal')
    sample=sample.replace('(intData A)', '(mixedData A)').replace('[sixMap,intData,','[sixMap,mixedData,').split('theorem atomCast')[0]+'end Tetra.Spike\n'
    trial('CorrectEntry',sample)
    change('FlippedEntry',sample,'intH A.y A.z false','-(intH A.y A.z false)')
if a.phase in ('endpoints','all'):
    base='''import SharpStability
open Tetra Tetra.Spike
example : IsGreatest admissibleCoefficients C := sharp_stability.1
example : IsLeast stabilityRatios C := sharp_stability.2.1
example : nieuwland (spike M) = Real.sqrt (4/(4-M)) := optimal_at_spike
example : nieuwland Sanity.regular = goal := minimum_attained
'''
    trial('OriginalTargets',base)
    change('HigherCoefficient',base,'admissibleCoefficients C','admissibleCoefficients (C+1/10^40)')
    change('LowerCoefficient',base,'stabilityRatios C','stabilityRatios (C-1/10^40)')
    change('WrongExtremizer',base,'nieuwland (spike M)','nieuwland Sanity.regular')
    change('WrongScale',base,'4/(4-M)','4/(4+M)')
    change('FlattenedProjection',load('Audit'),'(v 0, v 1)','(v 0, v 0)')
    change('BoundaryContact',load('Audit'),'interior (xy','(xy')
    change('RigidInsteadOfSimilar',load('SpikeSimilarity'),'(longest P)⁻¹ • P (σ i)','P (σ i)')
