from editorial import number,tag,verification,title
from html import escape
import hashlib,json,re,shutil
from pathlib import Path
def read_series(root,source,rows,site):
 lock=json.loads((root/'tensor-lock.json').read_text())
 source=source.resolve()
 names=set(re.findall(r'\]\((papers/\d+[-a-z0-9]+)\)',(source/'README.md').read_text()))
 assert names=={str(Path(x['path']).parent) for x in lock['papers']},'Public tensor paper list changed. Check the pending papers and update tensor-lock.json before publication.'
 mapping={r['slug']:r for r in rows}
 assert len({x['slug'] for x in lock['papers']})==len(lock['papers'])
 for p in lock['papers']:
  src=(source/p['path']).resolve()
  assert src.is_relative_to(source) and src.suffix=='.pdf'
  digest=hashlib.sha256(src.read_bytes()).hexdigest()
  if digest not in {p['sha256'],p.get('rebuild_sha256')}:raise ValueError('Changed paper: '+p['path'])
  if 'rebuilt' in p:
   # The PDF at the source revision predates the correction in its LaTeX.
   if hashlib.sha256((src.parent/'main.tex').read_bytes()).hexdigest()!=p['tex_sha256']:
    raise ValueError('W paper changed. Review and rebuild the correction.')
   src=root/'assets'/p['rebuilt']
   if hashlib.sha256(src.read_bytes()).hexdigest()!=p['rebuild_sha256']:raise ValueError('Unexpected W paper build')
  slug=p['slug']; r=mapping[slug];r['tensor']=p
  r['area']='Tensor geometry' if slug!='three-site-inequality' else 'Tensor geometry · Euclidean geometry'
  p['file']=src.name
  p['url']='https://github.com/DevSingh05/tensor-geometry/tree/'+lock['revision']+'/'+str(Path(p['path']).parent)
  if 'paper' not in r:
   dest=site/'results'/slug;dest.mkdir(parents=True,exist_ok=True)
   shutil.copyfile(src,dest/src.name)
   r['links']=[dict(label='Read the revised paper (PDF)' if slug=='w-rate' else 'Read the paper (PDF)',url=src.name),dict(label='Paper source',url=p['url'])]+r['links']
  else:
   assert r['paper']['commit']==lock['revision'] and r['paper']['file']==src.name
   r['pdf_path']=src
 return lock
def series_page(lock,lookup):
 intro='''<div class="mast"><div class="over">Research series</div><h1>Tensor geometry</h1><p class="lede">The first two papers ask how much matrix multiplication a tensor can produce. The third studies a related geometric question about intersecting balls.</p></div>'''
 for p in lock['papers']:
  r=lookup[p['slug']]
  ref='../results/'+p['slug']+'/'
  intro+=f'''<article class="pub"><div class="pub-info"><a href="../catalogue/index.html#r{number(r)}" class="num">No. {number(r)}</a>{tag(r)}{verification(r)}</div>
  <h2><a href="{ref}index.html">{title(p['title'])}</a></h2>
  <p>{escape(p['detail'])}</p>
  <div class="links"><a href="{ref}index.html">Read result</a><a href="{ref}read/index.html">Read online</a><a href="{ref}read/index.html#pdf">{'Revised PDF' if p['slug']=='w-rate' else 'PDF'}</a><a href="{ref+p['file']}" download>Download PDF</a><a href="{ref}citation.bib" download="{p['slug']}.bib">BibTeX</a><a href="{p["url"]}">Source</a></div></article>'''
 if 'steiner-matching' in lookup:
  intro+='<h2>Related geometry</h2><p><a href="../results/steiner-matching/index.html">A sharp matching bound for the Steiner lengths of tetrahedral faces</a> gives an inequality for four points and an application to Euclidean spectral points.</p>'
 return intro+'<p class="fine">Dev Pratap Singh · CC BY 4.0 · <a href="https://github.com/DevSingh05/tensor-geometry/tree/'+lock['revision']+'">Source revision '+lock['revision'][:9]+'</a></p>'
