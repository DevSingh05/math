from art import sculpture,thumb
from html import escape
import hashlib,json,re,shutil
from pathlib import Path
def cover(tpl):
 figs=''.join(('<div>' if m=='W' else '<div hidden>')+sculpture(m)+'</div>' for m in ['W','GHZ','Product'])
 picks=[('balls','three-site-inequality','Geometry','How far must balls expand to meet?','Preprint'),
 ('primes','prime-digits-151413','Number theory','Do prime digits follow a 15 : 14 : 13 pattern?','Open conjecture'),
 ('walk','mo-499047','Probability','How much ground does a random walk cover?','Written proof for review')]
 return tpl.replace('{SCULPTURES}',figs).replace('{PICKS}',''.join(f'<a class="pick" href="results/{slug}/index.html"><span class="tile {pic}">{thumb(pic)}</span><span class="work"><small>{area}</small><strong>{title}</strong></span><span class="method">{method}</span><span class="arrow">↗</span></a>' for pic,slug,area,title,method in picks))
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
   r['links']=[dict(label='Revised PDF' if slug=='w-rate' else 'Paper PDF',url=src.name),dict(label='Paper source',url=p['url'])]+r['links']
  else:
   assert r['paper']['commit']==lock['revision'] and r['paper']['file']==src.name
   r['pdf_path']=src
 return lock
def series_page(lock):
 intro='''<div class="mast"><div class="over">Research series</div><h1>Tensor geometry</h1><p class="lede">How efficiently can tensor copies produce matrix multiplication? The first two papers study rates. The third connects tensor capacities to the expansion of Euclidean balls.</p></div>'''
 for p in lock['papers']:
  ref='../results/'+p['slug']+'/'
  intro+=f'''<article class="pub"><span class="over">{escape(p["topic"])}</span><h2><a href="{ref}index.html">{escape(p['title'])}</a></h2><p>{escape(p["detail"])}</p><div class="links"><a href="{ref}index.html">Read result →</a><a href="{ref+p["file"]}">{'Revised PDF' if p['slug']=='w-rate' else 'PDF'}</a><a href="{p["url"]}">Source ↗</a></div></article>'''
 return intro+'<p class="fine">Dev Pratap Singh · Papers licensed under CC BY 4.0 · <a href="https://github.com/DevSingh05/tensor-geometry/tree/'+lock['revision']+'">Source revision '+lock['revision'][:9]+'</a></p>'
