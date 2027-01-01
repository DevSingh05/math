"""Presentation of research records. A result, its evidence and its credit are separate."""
from collections import Counter
from html import escape as esc, unescape
import re
from urllib.parse import quote
from art import thumb, sculpture
import bounds

RESULTS = dict(proof="Proof", counter="Disproof", partial="Partial result",
               bounds="Bounds", conditional="Conditional result", open="Open conjecture",
               computation="Reported computation")
METHODS = dict(written="Written argument", analysis="Argument and checks", enumeration="Exact computation",
               assisted="Computer-assisted", certificate="Exact certificates",
               formal="Formal proof", search="Numerical search", conjecture="Bounds and data",
               simulation="Argument and simulation", numeric="Numerical checks", finite="Finite checks")
LEAN = dict(stated="Stated result", part="Selected steps", none="No Lean claim")
PDF = {"curvature-records", "weyl-hierarchy", "vacuum-separation", "crossing-information", "mordell-rank-records", "tidal-information", "pure-derivatives", "atom-characterization", "phase-space-spectrum", "late-law-spectrum", "isogeny-criterion", "late-newtonian-explosions", "newtonian-lifetimes", "twisted-central-values", "borsuk-projectors", "palindromic-subsequences", "asymptotic-rank-three", "container-bases", "extended-machines", "growth-35142", "primitive-characters", "growth-25314", "permutation-ranks", "selmer-ranks", "circular-slices", "selmer-four", "joint-twists", "selmer-conductors", "spin-families", "selmer-prescription", "sharp-support", "perimeter-diagram", "sharp-inner-area", "paired-sha", "jacobi-towers", "square-boundary-partitions", "cheeger-nonagon", "disk-packing-deficit", "three-site-inequality", "small-tensor-spectrum", "w-rate", "prime-digits-151413", "automatic-progressions", "erdos-177", "steiner-matching", "tetrahedron-nieuwland", "boolean-interpolation", "jacobi-index", "progression-discrepancy", "reed-muller-covering", "reed-muller-spectrum"}
SUBJECTS = {
 "Number theory":"Primes, divisors and arithmetic sequences",
 "Combinatorics":"Permutations, partitions and graphs",
 "Probability":"Random walks, coverings and limit laws",
 "Tensor geometry":"Tensor ranks, capacities and conversion rates",
 "Geometry":"Convexity, volume and random subdivisions",
 "Analysis":"Asymptotics and dynamical systems",
 "Algebra":"Groups, matrices and identities",
 "Scheduling":"Density bounds and feasible schedules",
}

def number(r):
 return f'{r["number"]:02d}'

def title(s):
 """Escape a title and keep compounds such as W-tensors on one line."""
 return re.sub(r'\b([A-Z]-[A-Za-z]+)',r'<span class="nb">\1</span>',esc(s))

def ref(r):
 slug=r["slug"]
 for start,short in [('oeis-','OEIS '),('mo-','MO '),('mse-','Math.SE '),('arxiv-','arXiv '),('iis-','IIS-')]:
  if slug.startswith(start):
   return short+slug[len(start):].upper().replace('-A',' / A')
 return 'GHZ to EPR' if slug=='hypergraph-ghz-epr' else 'Paper'

def tag(r):
 k=r['result']
 detail=r.get('case')
 label=RESULTS[k]+(' · '+detail if detail else '')
 return f'<span class="finding {k}">{esc(label)}</span>'

def lean_text(r):
 if r['lean']=='none':return ''
 return 'Lean 4 · '+('stated result' if r['lean']=='stated' else 'selected steps')

def prepare(rows):
 assert len({r['number'] for r in rows})==len(rows)
 for r in rows:
  assert r['number']>0 and r['topic'] in SUBJECTS and r['result'] in RESULTS and r['method'] in METHODS
  assert (r['lean']!='none')==bool(r.get('lean_scope'))==bool(r.get('lean_link'))
  assert (r['scope']=='prior')==bool(r.get('earlier_by'))
  r['pdf']=r['slug'] in PDF
  r['has_note']='tensor' not in r
  r['origin']=ref(r)
  r['outcome']=RESULTS[r['result']]
  r['verification']=METHODS[r['method']]
  r['credit']=r.get('earlier_by') or ''
  r['subjects']=list(dict.fromkeys([r['topic'],*r.get('also',[])]))
  assert set(r['subjects'])<=SUBJECTS.keys()
  r['supplements']=0

def byline(r):
 bits=[' / '.join(r['subjects'])]
 if ref(r)!='Paper':bits.append(ref(r))
 if r['pdf']:bits.append('Research paper')
 if r.get('supplements'):bits.append(str(r['supplements'])+(' supplement' if r['supplements']==1 else ' supplements'))
 return ' · '.join(map(esc,bits))

def verification(r):
 k=r['lean']
 if k=='none':return f'<span class="method">{esc(METHODS[r["method"]])}</span>'
 return f'<span class="lean {k}" title="{esc(r["lean_scope"])}">{lean_text(r)}</span>'

def path(r,prefix='../'):
 return f'{prefix}results/{r["slug"]}/index.html'

def credit(r):
 if r.get('earlier_by'):return 'Earlier work · '+r['earlier_by']
 if r.get('overlap'):return 'Related prior work'
 return ''

def listing(r):
 extra = ' '.join([r['title'],r['extent'],r['slug'],r['teaser'],r.get('overlap',''),
                   r.get('lean_scope',''),METHODS[r['method']],*r['evidence'],
                   unescape(re.sub('<[^>]+>', ' ',r['source_html']+' '+r['summary_html']))])
 if r['result']=='counter':extra+=' disproof disproved refutation counterexample counterexamples'
 if r['result']=='open':extra+=' claim unsolved'
 if r['scope']=='prior':extra+=' prior result'
 if r['lean']!='none':extra+=' formalized formalised formal proof'
 if 'tensor' in r:extra+=' tensor geometry'
 if r['slug']=='three-site-inequality':extra+=' euclidean metric geometry'
 edition=''
 if r.get('bound_versions'):
  extra+=' '+bounds.keywords(r)
  v=r['bound_versions'][-1]
  edition=f'<span class="bound-index">{esc(bounds.label(r,v))} · {v["edition"]}</span>'
 identifier=number(r)
 data=dict(slug=r['slug'],num=r['number'],key=extra,topic='|'.join(r['subjects']),scope='paper' if 'tensor' in r else r['scope'],
           result=r['result'],lean=r['lean'],pdf=int(r['pdf']),note=int(r['has_note']),
           method=r['method'],title=r['short_title'],prior=int(r['scope']=='prior'),tensor=int('tensor' in r))
 attrs=' '.join(f'data-{k}="{esc(str(v))}"' for k,v in data.items())
 creditline=f'<span class="prior">{esc(credit(r))}</span>' if credit(r) else ''
 return f'''<a class="item" id="r{identifier}" href="{path(r)}" {attrs}>
 <span class="num">{identifier}</span>
 <span class="work"><span class="heading">{title(r["short_title"])}</span>
 <span class="meta">{byline(r)}</span>{edition}<span class="tease">{esc(r["teaser"])}</span></span>
 <span class="outcome">{tag(r)}{creditline}<span class="scope-line">{esc(r["extent"])}</span></span>
 <span class="verify-cell">{verification(r)}</span></a>'''

def catalogue(rows,template):
 def choices(labels,k):
  counts=Counter(t for r in rows for t in r['subjects']) if k=='topic' else Counter(r[k] for r in rows)
  return ''.join(f'<option value="{esc(v)}">{esc(t)} ({counts[v]})</option>' for v,t in labels.items() if counts[v])
 topics=sorted({t for r in rows for t in r['subjects']})
 totals=[('all','All',len(rows)),('pdf','Papers',sum(r['pdf'] for r in rows)),
         ('note','Notes',sum(r['has_note'] for r in rows)),('formal','Lean',sum(r['lean']!='none' for r in rows)),
         ('prior','Earlier work',sum(r['scope']=='prior' for r in rows))]
 tabs=''.join(f'<button data-view="{v}" aria-pressed="{str(v=="all").lower()}">{t} <span>{c}</span></button>' for v,t,c in totals)
 return (template.replace('{NUM}',str(len(rows))).replace('{VIEWS}',tabs)
         .replace('{TOPICS}',choices(dict(zip(topics,topics)),'topic'))
         .replace('{RESULTS}',choices(RESULTS,'result')).replace('{METHODS}',choices(METHODS,'method'))
         .replace('{LEAN}',choices(LEAN,'lean')).replace('{ROWS}',''.join(map(listing, rows))))

def credit_text(r):
 if r.get('earlier_by'):return f'<p class="credit">Earlier result by {esc(r["earlier_by"])}. See the attribution below.</p>'
 if r.get('overlap'):return f'<p class="credit">{esc(r["overlap"])}</p>'
 return ''

def mast(r):
 top=f'<a href="../../catalogue/index.html#r{number(r)}">Index / {number(r)}</a>'
 top+=f'<a href="../../catalogue/index.html?topic={quote(r["topic"])}">{esc(r["topic"])}</a>'
 if 'tensor' in r:top+='<a href="../../tensor-geometry/index.html">Tensor series</a>'
 return f'''<div class="mast"><div class="breadcrumb">{top}</div>{'<div class="kicker">Research paper</div>' if r['pdf'] else ''}
 <h1>{r.get("title_html") or title(r["title"])}</h1>
 <div class="signal">{tag(r)}<span>{esc(r["extent"])}</span></div>
 {credit_text(r)}</div>'''

def evidence(r):
 text=''.join('<li>'+esc(s)+'</li>' for s in r['evidence'] if 'lean 4' not in s.lower() and 'injection checked in lean' not in s.lower())
 if r.get('lean_scope'):
  text+='<li>'+verification(r)+' '+esc(r["lean_scope"])+'</li>'
 return f'''<section class="evidence" id="verification"><h2>Evidence</h2><ul>{text}</ul>
 <a class="fine" href="../../about/index.html">How to read the verification labels</a></section>'''

def related(rows,lookup):
 def sibling(slug):
  s=lookup[slug]
  return f'<a href="../{slug}/index.html"><span class="num">{number(s)}</span><span>{title(s["short_title"])}</span></a>'
 return '<nav class="related rows" aria-label="Related research"><h2>Related research</h2>'+''.join(map(sibling,rows))+'</nav>'

def subjects(rows):
 counts=Counter(t for r in rows for t in r['subjects'])
 return '<section class="subjects"><div class="shelf"><h2>Browse by field</h2></div><div class="fields">'+''.join(
  f'<a href="catalogue/index.html?topic={quote(t)}"><span>{esc(t)}</span><span class="num">{count}</span></a>'
  for t,count in sorted(counts.items(), key=lambda el:(-el[1],el[0])))+'</div></section>'

def home(rows,tpl):
 lookup={r['slug']:r for r in rows}
 picks=[('balls','three-site-inequality'),('primes','prime-digits-151413'),('walk','mo-499047'),('shuffle','mo-286057')]
 figures=''.join(('<div>' if m=='W' else '<div hidden>')+sculpture(m)+'</div>' for m in ['W','GHZ','Product'])
 def pick(pic,slug):
  r=lookup[slug]
  return f'''<a class="pick" href="{path(r,'')}"><span class="num">{number(r)}</span>
   <span class="tile {pic}">{thumb(pic)}</span><span class="work"><span class="meta">{byline(r)}</span>
   <strong>{title(r['short_title'])}</strong></span><span class="pick-tag">{tag(r)}</span></a>'''
 return (tpl.replace('{SCULPTURES}',figures).replace('{PICKS}',''.join(pick(*p) for p in picks))
         .replace('{NUM}',str(len(rows)))+subjects(rows))
