"""Generate the research collection. Does not publish or access the network."""
from pathlib import Path
from art import mark
from series import cover,read_series,series_page
import datetime, json, hashlib, re, shutil, subprocess, argparse
from urllib.parse import urljoin
from html import escape as e, unescape
from html.parser import HTMLParser
root=Path(__file__).resolve().parent
ap=argparse.ArgumentParser()
ap.add_argument('--base',default='https://devsingh05.github.io/math/')
ap.add_argument('--math-repo',type=Path,help='Read research Markdown from a local math checkout at the given revision')
ap.add_argument('--revision',default='b95f1be7fb1a9ae7cfcaefd6d3e6d3ccb9bad7d0')
ap.add_argument('--tensor-repo',type=Path,default=root/'tensor-source')
args=ap.parse_args()
base=args.base.rstrip('/')+'/'
assert base.startswith(('https://','http://localhost','http://127.0.0.1'))
site=root/'site'
outputs=set()
math='https://github.com/DevSingh05/math'
rev=args.revision
assert re.fullmatch('[0-9a-f]{40}',rev)
source=args.math_repo if args.math_repo else root/'sources'
profiles={'stated':'Lean · stated claim','part':'Lean · selected steps','none':'','unspecified':'Lean · scope to confirm'}
def save(p,data):
 if p in outputs: raise ValueError('Duplicate route '+p)
 outputs.add(p)
 f=site/p
 f.parent.mkdir(parents=True,exist_ok=True)
 f.write_text(data,encoding='utf-8')
def plain(v):
 return ' '.join(unescape(re.sub('<[^>]*>','',v)).split())
def route(r):return 'results/'+r['slug']+'/'
def btn(u,k):
 download=' download' if u=='citation.bib' else ''
 return f'<a href="{e(u)}"{download}>{e(k)}</a>'
def links(rows):return '<div class="links">'+''.join(btn(a['url'],a['label']) for a in rows)+'</div>'
def page(path,title,description,body,meta='',kind='paper'):
 back='../'*path.count('/')
 url=base+path
 desc=plain(description)[:240]
 navs=[('tensor-geometry/','Tensor geometry'),('catalogue/','Index'),('experiments/','Experiments'),('history/','Updates')]
 nav=''.join('<a '+('aria-current="page" ' if path==u else '')+'href="'+back+u+'index.html">'+name+'</a>' for u,name in navs)

 save(path+'index.html',f'''<!doctype html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>{e(title)} · Dev Pratap Singh</title>
<meta name="description" content="{e(desc)}"><link rel="canonical" href="{e(url)}">
<meta property="og:title" content="{e(title)}"><meta property="og:description" content="{e(desc)}">
<meta property="og:url" content="{e(url)}"><meta property="og:type" content="{'article' if path.startswith('results/') else 'website'}">
<link rel="icon" href="{back}research-mark.svg" type="image/svg+xml"><link rel="stylesheet" href="{back}site.css">{meta}</head>
<body><a class="skip" href="#content">Skip to content</a><header><a href="{back}index.html">{mark()}Dev Pratap Singh</a><nav aria-label="Primary">{nav}<a href="{math}">GitHub ↗</a></nav></header>
<main id="content" class="{kind}">{body}</main>
<footer>Dev Pratap Singh &nbsp;·&nbsp; {btn(back+'about/index.html','About and verification')} &nbsp;·&nbsp; {btn(math,'Source')} &nbsp;·&nbsp; {btn(math+'/issues','Report an error')}</footer></body></html>''')
class CheckInline(HTMLParser):
 def handle_starttag(self,tag,attrs):
  assert tag in ('a','strong','b','i','em','sub','sup','span','div','br','code'),(tag,attrs)
  for k,v in attrs:
   assert (k=='href' and v.startswith('https://')) or k=='class',(tag,k,v)
from notes import render_note
from external import EXTERNAL,render_external
from collections import Counter
from urllib.parse import quote
def log(rows,location=False):
 return ''.join(f'<div class="timeline"><time>{date}</time>'+(f'<br>{btn("../"+route(r)+"index.html",r["title"])}' if location else '')+f'<p>{e(info)}</p></div>' for date,info,r in sorted(rows,key=lambda t:t[0],reverse=True))
def preprint(r):
 p=r['paper'];path=route(r);file=r['pdf_path'];d=p['date']
 assert hashlib.sha256(file.read_bytes()).hexdigest()==p['sha256']
 dest=site/path;dest.mkdir(parents=True,exist_ok=True)
 shutil.copyfile(file,dest/file.name)
 tags={'citation_title':r['title'],'citation_author':p['author'],'citation_publication_date':d.replace('-','/'),'citation_pdf_url':base+path+file.name}
 meta=''.join(f'<meta name="{k}" content="{e(v)}">' for k,v in tags.items())
 project=r['links'][-1]['url']
 bib='@misc{'+p['bib_key']+',\n  author = {'+p['bib_author']+'},\n  title = {'+r['title']+'},\n  year = {'+d[:4]+'},\n  howpublished = {Preprint},\n  url = {'+project+'}\n}\n'
 save(path+'citation.bib',bib)
 details=(root/'templates'/p['detail']).read_text().replace('{COMMIT}',p['commit'])
 intro='<p class="lede">'+e(p['author'])+' &nbsp;·&nbsp; '+datetime.date.fromisoformat(d).strftime('%d %B %Y')+'</p>'
 intro+=links([dict(label='Read the PDF',url=file.name),r['links'][0],dict(label='BibTeX',url='citation.bib'),dict(label='Review question',url='#review')])
 body=f'''{intro}<h2>Abstract</h2><div class="body">{p['abstract_html']}</div>{details}
 <h2>What the proof covers</h2><p>{e(p['review'])}</p><h2 id="review">Question for reviewers</h2><p class="fact">{e(p['review_question'])}</p>
 <p class="fine">{e(p['credit'])}</p><h2>Sources and data</h2>{links(r['links'][1:])}
 <p class="fine">Source revision {btn("https://github.com/DevSingh05/tensor-geometry/commit/"+p["commit"],p["commit"][:10])} · Paper under <a href="https://creativecommons.org/licenses/by/4.0/">CC BY 4.0</a></p>
 <details><summary>Cite this paper</summary><pre>{e(bib)}</pre></details>'''
 return body,meta
def record(r):
 n=r['slug']; meta=''; lean=profiles[r['lean']]
 body=f'''<div class="mast"><div class="over">{e(r['area'])} &nbsp; / &nbsp; {e(r['verdict'])}</div><h1>{r.get('title_html') or e(r['title'])}</h1></div>'''
 if 'tensor' in r:body='<a class="back" href="../../tensor-geometry/index.html">← Tensor geometry series</a>'+body
 if 'paper' in r:
  pb,meta=preprint(r);body+=pb
 else:
  note='tensor' not in r
  if n in EXTERNAL:render_external(r,page,route)
  elif note:render_note(r,source,rev,page,route)
  if n=='prime-digits-151413':
   file=source/n/'Prime-Digits.pdf'
   shutil.copyfile(file,site/route(r)/file.name)
   r['links'].insert(0,dict(label='Paper PDF',url=file.name))
  actions=([dict(label='Read the research note',url='note/index.html')] if note else [])+r['links']
  if n in ('mo-499047','prime-digits-151413'):actions.insert(1,dict(label='Try the experiment',url='#experiment'))
  body+=f'''<div class="src">{r['source_html']}</div>{links(actions)}
  <div class="fact"><div class="over">{e(r['label'])}</div><div class="display">{r['value_html']}</div><p class="fine">{r['note_html']}</p></div>
  <div class="body">{r['summary_html']}</div>
  <h2>Verification</h2><p>{e(" · ".join(r['evidence']))}</p>
  <p class="fine">{(e(lean)+". ") if lean else ""}<a href="../../about/index.html">What these checks establish</a></p>'''
 if n in ('mo-499047','prime-digits-151413'):
  body+=(root/'templates'/('walk.html' if n=='mo-499047' else 'prime.html')).read_text()
 if n in ('w-rate','small-tensor-spectrum','prime-digits-151413'):
  body+=cite_paper(r)
 if r['history']:body+='<h2>History</h2>'+log([(d,t,r) for d,t in r['history']])
 body+='<section class="related"><h2>Related research</h2>'+''.join(btn('../'+k+'/index.html',by_slug[k]['title']+' →') for k in r['related'])+'</section>'
 body+='<p class="fine">'+btn('../../catalogue/index.html?topic='+quote(r['topic']), 'More in '+r['topic'].lower())+' &nbsp; · &nbsp; '+btn(math+'/issues/new?title='+quote('Review · '+n),'Flag an error or earlier work')+'</p>'
 page(route(r),r['title'],r['teaser'],body,meta)
def listing(r):
 n=r['slug'];lean=profiles[r['lean']]
 return f'''<a class="item" href="../{route(r)}index.html" data-topic="{e(r["topic"])}" data-slug="{n}" data-tensor="{int('tensor' in r)}" data-scope="{'paper' if 'tensor' in r else r['scope']}" data-lean="{r['lean']}" data-key="{e(n+' '+plain(r['source_html'])+' '+plain(r['summary_html']))}">
 <span class="status {r['scope']}">{e(r['verdict'])}</span><span><span class="heading">{r.get('title_html') or e(r['title'])}</span><span class="tease">{e(r['teaser'])}</span><span class="meta">{e(r['topic'])} · {e(n)}</span></span><span class="fine right">{e(lean or ' · '.join(r['evidence']))}</span></a>'''
def cite_paper(r):
 n=r['slug']
 title={'w-rate':'The rate of conversion of W-tensors into matrix multiplication','small-tensor-spectrum':'The matrix-multiplication spectrum of small tensors after $\\omega = 9/4$: matched ranks, square-zero radicals and certified conversion rates','prime-digits-151413':'The 15:14:13 Conjecture. Prime Last Digits in Three Neighboring Bases'}[n]
 key='Singh2026'+''.join(x.title() for x in n.split('-'))
 bib='@misc{'+key+',\n  author = {Singh, Dev Pratap},\n  title = {'+title+'},\n  year = {2026},\n  howpublished = {Preprint},\n  url = {'+base+route(r)+'}\n}\n'
 save(route(r)+'citation.bib',bib)
 return '<details><summary>Cite the paper</summary><pre>'+e(bib)+f'</pre><a href="citation.bib" download="{n}.bib">Download BibTeX</a></details>'
rows=[]
for f in sorted((root/'records').glob('*.json')):
 r=json.loads(f.read_text());n=r['slug']
 assert re.fullmatch('[a-z0-9][a-z0-9.-]*',n) and f.stem==n and n not in [s['slug'] for s in rows]
 assert r['scope'] in ('paper','prior','answer','open','partial') and r['lean'] in profiles and r['title'] and r['evidence']
 assert all(a['url'].startswith('https://') for a in r['links'])
 if r.get('title_html'): assert plain(r['title_html'])==r['title']
 for data in [r,r.get('paper',{})]:
  for key,s in data.items():
   if key.endswith('_html'):CheckInline().feed(s)
 rows.append(r)
rows.sort(key=lambda r:(r['order'],r['slug']))
site.mkdir(exist_ok=True)
shutil.copyfile(root/'assets/site.css',site/'site.css')
lock=read_series(root,args.tensor_repo,rows,site)
page('tensor-geometry/','Tensor geometry','Papers on conversion rates, matrix multiplication and ball expansion.',series_page(lock))
by_slug={r['slug']:r for r in rows}
save('research-mark.svg',mark().replace('<svg ','<svg xmlns="http://www.w3.org/2000/svg" '))
from concurrent.futures import ThreadPoolExecutor
with ThreadPoolExecutor(max_workers=4) as pool:
 list(pool.map(record,rows))
history=[(d,t,r) for r in rows for d,t in r['history']]
page('history/','Updates and corrections','Dated changes from the research catalogue.','<div class="mast"><div class="over">Research log</div><h1>Updates and corrections</h1><p>Selected changes and corrections. <a href="https://github.com/DevSingh05/math/blob/main/corrections-2026-12-06/README.md">Earlier priority corrections · 6 December 2026</a></p></div>'+log(history,True))
description='Proofs, counterexamples and open questions in combinatorics, number theory and geometry.'
topics=Counter(r['topic'] for r in rows)
chips='<div class="more">'+''.join(btn('catalogue/index.html?topic='+quote(t),f'{t} · {topics[t]}') for t in sorted(topics))+'</div>'
home=cover((root/'templates/cover.html').read_text())+'<h2>Browse by field</h2>'+chips
home+='<p class="fine">Explore '+str(len(rows))+' entries, from open questions to checked counterexamples. '+btn('about/index.html','About this collection')+'</p>'
page('','Mathematical research',description,home,kind='home')
page('experiments/','Experiments','Interactive figures and numerical experiments from the papers.',(root/'templates/experiments.html').read_text())
page('about/','About the research','Mathematical scope, authorship and verification.',(root/'templates/about.html').read_text())
filters=(root/'templates/search.html').read_text().replace('{TOPICS}',''.join('<option>'+e(t)+'</option>' for t in sorted(set(r['topic'] for r in rows)))).replace('{NUM}',str(len(rows))).replace('{PRIOR}',str(sum(r['scope']=='prior' for r in rows)))
page('catalogue/','Research catalogue',description,filters.replace('{ROWS}',''.join(map(listing,rows))),kind='home')
save('CONTENTS.md','# Mathematical research by Dev Pratap Singh\n\n'+description+'\n\n'+''.join('- ['+r["title"].replace('[','\\[').replace(']','\\]')+']('+base+route(r)+') · '+r['verdict']+(' · '+profiles[r['lean']] if profiles[r['lean']] else '')+'\n' for r in rows))
paths=sorted(Path(p).parent.as_posix() for p in outputs if p.endswith('index.html'))
save('sitemap.xml','<?xml version="1.0" encoding="UTF-8"?>\n<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">'+''.join('<url><loc>'+e(base+(p+'/' if p!='.' else ''))+'</loc></url>\n' for p in paths)+'</urlset>')
save('catalogue.json',json.dumps([{**{k:r[k] for k in ('slug','title','scope','lean','verdict','area','topic','teaser','related')},'series':'tensor-geometry' if 'tensor' in r else None} for r in rows],indent=2,ensure_ascii=False))
print(f'{len(rows)} results, {len(paths)} HTML pages, {len(history)} updates')

save('revisions.json',json.dumps({'DevSingh05/math':rev,'DevSingh05/tensor-geometry':lock['revision'],**{ext['repo']:ext['commit'] for ext in EXTERNAL.values()}},indent=2))
