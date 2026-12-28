"""Generate the research collection. Does not publish or access the network."""
from pathlib import Path
from art import mark
import papers
import publication
import bounds
import typeset
from mathspace import space_operators
import rail
from series import read_series,series_page
import editorial as ed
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
ap.add_argument('--reuse-readers',action='store_true',help='Reuse readers whose pinned PDFs are unchanged')
args=ap.parse_args()
base=args.base.rstrip('/')+'/'
assert base.startswith(('https://','http://localhost','http://127.0.0.1'))
site=root/'site'
outputs=set()
math='https://github.com/DevSingh05/math'
rev=args.revision
assert re.fullmatch('[0-9a-f]{40}',rev)
source=args.math_repo if args.math_repo else root/'sources'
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
 download=' download' if u=='citation.bib' or k in ('Download PDF','Standalone checks') else ''
 return f'<a href="{e(u)}"{download}>{e(k)}</a>'
def links(rows):
 if rows and rows[0]['url'].endswith('.pdf') and '/' not in rows[0]['url']:
  first=rows[0]
  rows=[dict(url='read/index.html',label='Read online'),
        dict(url='read/index.html#pdf',label=first['label']),
        dict(url=first['url'],label='Download PDF')]+rows[1:]
 return '<div class="links">'+''.join(btn(a['url'],a['label']) for a in rows)+'</div>'
def page(path,title,description,body,meta='',kind='paper'):
 back='../'*path.count('/')
 style='site.css'
 if 'class="tracked-bound"' in body or 'class="bound-index"' in body:
  style+='?v='+hashlib.sha256((root/'assets/site.css').read_bytes()).hexdigest()[:12]
 url=base+path
 desc=plain(description)[:240]
 navs=[('catalogue/','Index'),('tensor-geometry/','Tensor geometry'),('experiments/','Experiments'),('history/','Updates'),('about/','About')]
 nav=''.join('<a '+('aria-current="page" ' if path==u or (u=='catalogue/' and path.startswith('results/')) else '')+'href="'+back+u+'index.html">'+name+'</a>' for u,name in navs)

 if path.startswith('results/') and '/note/' in path:
  slug=path.split('/')[1]; no=ed.number(by_slug[slug])

  body=body.replace('← Result overview',f'← {no} / Result overview')
  if path.endswith('/note/'):
   body=body.replace('<article class="reading">',f'<article class="reading"><div class="note-label">Note {no} · {ed.ref(by_slug[slug])}</div>',1)
 body=space_operators(body)
 if path.startswith('results/'):
  entry=by_slug[path.split('/')[1]]
  body=rail.build(path,body,entry,ed.number(entry),entry['tensor']['file'] if 'tensor' in entry else entry.get('local_pdf'))
 save(path+'index.html',f'''<!doctype html>
<html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>{e(title)} · Dev Pratap Singh</title>
<meta name="description" content="{e(desc)}"><link rel="canonical" href="{e(url)}">
<meta property="og:title" content="{e(title)}"><meta property="og:description" content="{e(desc)}">
<meta property="og:url" content="{e(url)}"><meta property="og:type" content="{'article' if path.startswith('results/') else 'website'}">
<link rel="icon" href="{back}research-mark.svg" type="image/svg+xml"><link rel="stylesheet" href="{back}{style}">{meta}</head>
<body><a class="skip" href="#content">Skip to content</a><header><a href="{back}index.html">{mark()}Dev Pratap Singh</a><nav aria-label="Primary">{nav}<a href="{math}">GitHub</a></nav></header>
<main id="content" class="{kind}">{body}</main>
<footer><span>Curated by Astra and Dev Pratap Singh.</span><div>{btn(back+'about/index.html','About and verification')}{btn(math,'Source')}{btn(math+'/issues','Report an error')}</div></footer></body></html>''')
class CheckInline(HTMLParser):
 def handle_starttag(self,tag,attrs):
  assert tag in ('a','strong','b','i','em','sub','sup','span','div','br','code'),(tag,attrs)
  for k,v in attrs:
   assert (k=='href' and v.startswith('https://')) or k=='class',(tag,k,v)
from notes import render_note
from external import EXTERNAL,render_external
from urllib.parse import quote
def log(rows,location=False):
 return ''.join(f'<div class="timeline"><time>{date}</time>'+(f'<br>{btn("../"+route(r)+"index.html#"+anchor,r["title"])}' if location else '')+f'<p>{e(info)}</p></div>' for date,info,r,anchor in sorted(rows,key=lambda t:t[0],reverse=True))
def preprint(r):
 p=r['paper'];path=route(r);file=r['pdf_path'];d=p['date']
 assert hashlib.sha256(file.read_bytes()).hexdigest()==p['sha256']
 dest=site/path;dest.mkdir(parents=True,exist_ok=True)
 shutil.copyfile(file,dest/file.name)
 details=(root/'templates'/p['detail']).read_text().replace('{COMMIT}',p['commit'])
 intro='<p class="lede">'+e(p['author'])+' &nbsp;·&nbsp; '+'<span class="nb">'+datetime.date.fromisoformat(d).strftime('%d %B %Y')+'</span></p>'
 intro+=links([dict(label='Read the paper (PDF)',url=file.name),r['links'][0],dict(label='Review question',url='#review')])
 body=f'''{intro}<h2>Abstract</h2><div class="body">{p['abstract_html']}</div>{details}
 <h2>What the proof covers</h2><p>{e(p['review'])}</p><h2 id="review">Question for reviewers</h2><p class="fact">{e(p['review_question'])}</p>
 {'<p class="fine">'+e(p['credit'])+'</p>' if p['credit'] else ''}<h2>Sources and data</h2>{links(r['links'][1:])}
 <p class="fine">Source revision {btn("https://github.com/DevSingh05/tensor-geometry/commit/"+p["commit"],p["commit"][:10])} · Paper under <a href="https://creativecommons.org/licenses/by/4.0/">CC BY 4.0</a></p>'''
 return body
def record(r):
 n=r['slug'];dates=[]
 title=papers.PAPERS[n][1] if r['pdf'] else r['title']
 panel,meta,bib=publication.citation(r,base+route(r),title)
 save(route(r)+'citation.bib',bib)
 for v in r.get('bound_versions', []):
  save(route(r)+'editions/'+v['pin'][:12]+'.bib',publication.edition_citation(r,v))
 body=ed.mast(r)+panel
 if 'paper' in r:
  body+=preprint(r)+ed.evidence(r)
 else:
  note='tensor' not in r
  if n in EXTERNAL:render_external(r,page,route)
  elif note:r['supplements']=render_note(r,source,r.get('source_commit',rev),page,route)-1
  if r.get('local_pdf'):
   file=source/n/r.get('source_subdir','')/r['local_pdf']
   shutil.copyfile(file,site/route(r)/file.name)
   r['links'].insert(0,dict(label='Read the paper (PDF)',url=file.name))
  actions=([dict(label='Research note' if r['pdf'] else 'Read the note',url='note/index.html')] if note else [])+r['links']
  if r['pdf'] and note:actions.insert(0,actions.pop(1))
  if r.get('lean_link') and not any('Lean' in a['label'] for a in actions):actions.append(dict(label='Lean source',url=r['lean_link']))
  if n in ('mo-499047','prime-digits-151413','progression-structures',papers.PROGRESSION):actions.insert(1,dict(label='Try the experiment',url='#experiment'))
  src=r['source_html'];summary=f'<div class="body">{r.get("typeset_summary") or r["summary_html"]}</div>'
  if r['pdf']:
   # A paper page opens like a paper: author and date, then the abstract from its LaTeX source.
   src,found=re.subn(r'Dev Pratap Singh, (\d{1,2} \w{3} \d{4}) · ',lambda m:dates.append(m.group(1)) or '',src);assert found==1
   body+='<p class="lede byline">Dev Pratap Singh &nbsp;·&nbsp; <span class="nb">'+datetime.datetime.strptime(dates.pop(),'%d %b %Y').strftime('%d %B %Y')+'</span></p>'
   summary=f'<h2>Abstract</h2><div class="body abstract">{r["abstract_typeset"]}</div><h2>Summary</h2>'+summary
  heading = '' if r['pdf'] else '<h2 id="statement">Statement and scope</h2>'
  body+=f'''<div class="src">{src}</div>{links(actions)}{heading}
  <div class="fact"><div class="over">{r.get('typeset_label') or e(r['label'])}</div><div class="display">{r.get('typeset_value') or r['value_html']}</div><p class="fine">{r.get('typeset_note') or r['note_html']}</p>{bounds.overview(r)}</div>
  {summary}
  {ed.evidence(r)}'''
 if n in ('mo-499047','prime-digits-151413'):
  body+=(root/'templates'/('walk.html' if n=='mo-499047' else 'prime.html')).read_text()
 if n=='progression-structures':
  body+=(root/'templates/progression-structures.html').read_text()
 if n==papers.PROGRESSION:
  # The example and the published verification script use the same sign word.
  word=re.search(r'const y="([+-]+)"', (source/n/'Record.html').read_text())[1]
  assert len(word)==9000
  body+=(root/'templates/progression.html').read_text().replace('@@HALF_ROWS@@',word)
 body+=publication.history(r)
 body+=ed.related(r['related'],by_slug)
 body+='<p class="fine">'+btn('../../catalogue/index.html?topic='+quote(r['topic']), 'More in '+r['topic'].lower())+' &nbsp; · &nbsp; '+btn(math+'/issues/new?title='+quote('Review · '+n),'Flag an error or earlier work')+'</p>'
 if r['pdf']:
  if args.reuse_readers and (root.parent/route(r)/'read/index.html').is_file():
   # Source manifest checked above the build loop. Also require identical PDFs.
   folder=site/route(r)
   pdf,=folder.glob('*.pdf')
   published=root.parent/route(r)
   # Regenerate only the changed edition. Readers for every unrelated paper
   # can be preserved byte for byte when the catalogue gains a new version.
   if (published/pdf.name).is_file() and pdf.read_bytes()==(published/pdf.name).read_bytes():
    shutil.copytree(published/'read',folder/'read')
   else:
    papers.make_page(n,source,args.tensor_repo,site)
  else:
   papers.make_page(n,source,args.tensor_repo,site)
  outputs.add(route(r)+'read/index.html')
  first_heading=body.index('<h2')
  body=body[:first_heading]+publication.statements(site/route(r)/'read/index.html')+body[first_heading:]
  if n=='prime-digits-151413':
   body=body.replace('https://github.com/DevSingh05/math/blob/main/prime-digits-151413/Prime-Digits.pdf','read/index.html#pdf')
 page(route(r),r['title'],r['teaser'],body,meta)
rows=[]
for f in sorted((root/'records').glob('*.json')):
 r=json.loads(f.read_text());n=r['slug']
 if n==papers.ENDPOINT:r['local_pdf']='Endpoint-Counting.pdf'
 assert re.fullmatch('[a-z0-9][a-z0-9.-]*',n) and f.stem==n and n not in [s['slug'] for s in rows]
 assert r['scope'] in ('paper','prior','answer','open','partial') and r['lean'] in ed.LEAN and r['title'] and r['evidence']
 assert all(a['url'].startswith('https://') for a in r['links'])
 if r.get('title_html'): assert plain(r['title_html'])==r['title']
 for data in [r,r.get('paper',{})]:
  for key,s in data.items():
   if key.endswith('_html'):CheckInline().feed(s)
 rows.append(r)
rows.sort(key=lambda r:(r['order'],r['slug']))
site.mkdir(exist_ok=True)
shutil.copyfile(root/'assets/site.css',site/'site.css')
save('citation.js',(root/'assets/citation.js').read_text())
assert set(publication.HISTORY)=={r['slug'] for r in rows}
lock=read_series(root,args.tensor_repo,rows,site)
papers.check_sources(source,args.tensor_repo)
papers.assets(site)
for r in rows:
 if r['slug'] in papers.LOCAL_TEX:
  r['local_pdf']='Tetrahedron.pdf' if r['slug']==papers.NIEUWLAND else Path(papers.LOCAL_TEX[r['slug']]).with_suffix('.pdf').name
for r in rows:bounds.prepare(r,publication.HISTORY[r['slug']])
ed.prepare(rows)
typeset.prepare(root,rows)
by_slug={r['slug']:r for r in rows}
page('tensor-geometry/','Tensor geometry','Papers on conversion rates, matrix multiplication and ball expansion.',series_page(lock,by_slug))
save('research-mark.svg',mark().replace('<svg ','<svg xmlns="http://www.w3.org/2000/svg" '))
from concurrent.futures import ThreadPoolExecutor
with ThreadPoolExecutor(max_workers=4) as pool:
 list(pool.map(record,rows))
history=[]
for r in rows:
 for v in reversed(publication.HISTORY[r['slug']]):
  if v['kind']!='catalogue':
   anchor,detail=bounds.update(r,v)
   history.append((v['date'],detail,r,anchor))
page('history/','Updates and corrections','Dated changes from the research catalogue.','<div class="mast"><div class="over">Research log</div><h1>Updates and corrections</h1><p>First records, selected revisions and corrections. Each title links to the dated sources. <a href="https://github.com/DevSingh05/math/blob/main/corrections-2026-12-06/README.md">Earlier priority corrections · 6 December 2026</a></p></div>'+log(history,True))
description='Papers, proofs, counterexamples and open problems in tensor geometry, number theory, probability and combinatorics.'
home=ed.home(rows,(root/'templates/cover.html').read_text())
page('','Mathematical research',description,home,kind='home')
page('experiments/','Experiments','Interactive figures and numerical experiments from the papers.',(root/'templates/experiments.html').read_text())
page('about/','About the research','Mathematical scope, authorship and verification.',(root/'templates/about.html').read_text())
index=ed.catalogue(rows,(root/'templates/search.html').read_text())
page('catalogue/','Research index',description,index,kind='index')
def row_md(r):
 title=r['short_title'].replace('[','\\[').replace(']','\\]')
 link='['+title+']('+base+route(r)+')'
 result=r['outcome']+(' · '+r['case'] if r.get('case') else '')
 fields=[ed.number(r),link,' / '.join(r['subjects']),result,ed.lean_text(r) or r['verification'],ed.credit(r)]
 return '| '+' | '.join(f.replace('|','\\|') for f in fields)+' |'
save('CONTENTS.md','# Mathematical research by Dev Pratap Singh\n\n[Search the index]('+base+'catalogue/) · [Verification and credit]('+base+'about/)\n\n| No. | Work | Subject | Result | Evidence | Credit |\n|---|---|---|---|---|---|\n'+'\n'.join(row_md(r) for r in rows)+'\n')
paths=sorted(Path(p).parent.as_posix() for p in outputs if p.endswith('index.html'))
save('sitemap.xml','<?xml version="1.0" encoding="UTF-8"?>\n<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">'+''.join('<url><loc>'+e(base+(p+'/' if p!='.' else ''))+'</loc></url>\n' for p in paths)+'</urlset>')
save('catalogue.json',json.dumps([{**{k:r[k] for k in ('number','slug','title','short_title','scope','result','outcome','extent','lean','method','verification','verdict','area','topic','subjects','origin','teaser','related','pdf','has_note','supplements','credit','evidence')},'case':r.get('case'),'lean_link':r.get('lean_link'),'lean_scope':r.get('lean_scope'),'overlap':r.get('overlap'),'series':'tensor-geometry' if 'tensor' in r else None,**({'tracked_bound':r['tracked_bound'],'bound_versions':r['bound_versions']} if r.get('bound_versions') else {})} for r in rows],indent=2,ensure_ascii=False))
print(f'{len(rows)} results, {len(paths)} HTML pages, {len(history)} updates')

save('revisions.json',json.dumps({'DevSingh05/math':rev,**{'DevSingh05/math/'+r['slug']:r['source_commit'] for r in rows if 'source_commit' in r},'DevSingh05/tensor-geometry':lock['revision'],**{ext['repo']:ext['commit'] for ext in EXTERNAL.values()}},indent=2))
