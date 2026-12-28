"""Fail closed on stale project files, unexpected dependencies or altered axiom lists."""
from pathlib import Path
import hashlib,re,sys,json
src=Path(__file__).resolve().parent
obj=Path(sys.argv[1]).resolve()
def require(test,message):
    if not test:raise ValueError(message)
modules={p.stem:p for p in src.glob('*.lean')}
seen=set()
def visit(n):
    if n in seen:return
    seen.add(n)
    for m in re.findall(r'^import ([\w.]+)',modules[n].read_text(),re.M):
        if not m.startswith(('Mathlib.', 'Std.')) and m!='Std':visit(m)
visit('Passage')
print('Main theorem closure:',len(seen),'project modules')
require(len(seen)==370,'unexpected module count')
visit('SharpStability')
require(seen==modules.keys(),'unexpected or missing audit sources')
stored=json.loads((obj/'sources.json').read_text())
require(set(stored)==set(modules),'incomplete source digests')
for n,p in sorted(modules.items()):
    if n in stored:require(stored[n]==hashlib.sha256(p.read_bytes()).hexdigest(),'changed source: '+n)
    require((obj/(n+'.olean')).is_file(),'missing compilation: '+n)
    token=re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|extern|implemented_by|opaque|sorryAx|run_tac|run_cmd|elab|macro|nonrec|partial)\b|#eval|set_option (debug|linter|autoImplicit)',p.read_text())
    require(not token,'review token in '+n+': '+str(token))
axioms={'propext','Classical.choice','Quot.sound'}
checked={}
for name in sorted(modules):
    log=(obj/(name+'.log')).read_text()
    require('error:' not in log and 'warning:' not in log,'check build output for '+name)
    for t,raw in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",log):
        used={s.strip() for s in raw.split(',')}
        require(used<=axioms,'unexpected axiom in '+t)
        checked[t]=used
for t in ['Tetra.sharp_stability','Tetra.sharp_stability_formula','Tetra.complete_bound',
          'Tetra.Spike.equality_nonregular','Tetra.Spike.optimal_at_spike','Tetra.Spike.reject_last_digit',
          'Tetra.Spike.sharpness','Tetra.Spike.precise','Tetra.Spike.upper','Tetra.Spike.exists_unique_height',
          'Tetra.sharp_in_matrix_coordinates','FourVertices.equivalent','Tetra.Spike.right_branch',
          'Tetra.Spike.from_patch','Tetra.Spike.place_left','Tetra.oriented_sharper_lt',
          'Tetra.normal_bound','Tetra.equality_shape','Tetra.greatest_coefficient','Tetra.sharp_coefficient_lower','Tetra.factor_185','Tetra.oriented_quarter','Tetra.Sanity.guaranteed_transit','Tetra.stability','Tetra.minimum_iff','Tetra.uniform_transit','Tetra.minimum_attained',
          'Tetra.sharp_minimum','Tetra.endpoint_iff','Tetra.regular_upper','Tetra.tetrahedron_conjecture',
          'Tetra.Far.roots_valid','Tetra.Sanity.transit_iff','IndependentCheck.exact_boundary',
          'IndependentCheck.audit','FourVertices.matrix_minimum','FourVertices.scale_set',
          'FourVertices.number_eq','FourVertex.passes_iff','FourVertex.four_vertex_minimum']:
    require(checked.get(t)==axioms,'missing or unexpected axiom report for '+t)
print(len(seen),'Lean sources checked. No forbidden tokens or compiler warnings.')
print(len(checked),'axiom reports passed the allowlist.')
print('Source digests recorded by build:',len(stored))
