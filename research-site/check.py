from pathlib import Path
from lxml import html
from urllib.parse import urlsplit,unquote
import os
s=Path(__file__).resolve().parent/'site'
urls=[];broken=[];count=0
for p in s.rglob('*.html'):
 d=html.fromstring(p.read_text())
 urls.extend(d.xpath('//link[@rel="canonical"]/@href'))
 for v in d.xpath('//a/@href|//link[@rel="stylesheet"]/@href'):
  if v.startswith(('https://','http://')):continue
  u=urlsplit(v)
  rel,frag=unquote(u.path),unquote(u.fragment)
  f=(p.parent/rel).resolve() if rel else p
  count+=1
  if not f.is_file() or frag and not html.fromstring(f.read_text()).xpath('//*[@id=$id]',id=frag):broken.append((p.name,v))
print('local links',count,'broken',broken[:10],len(urls),len(set(urls)))
assert not broken and len(set(urls)) == len(urls)
import json,xml.etree.ElementTree as ET
rows=json.loads((s/'catalogue.json').read_text())
assert {p.parent.name for p in (s/'results').glob('*/index.html')}=={r['slug'] for r in rows}
assert len(rows)==len(html.fromstring((s/'catalogue/index.html').read_text()).xpath('//a[@class="item"]'))
assert {x[0].text for x in ET.parse(s/'sitemap.xml').getroot()}==set(urls)
import hashlib
lock=json.loads((s.parent/'tensor-lock.json').read_text())
series=html.fromstring((s/'tensor-geometry/index.html').read_text())
assert len(series.xpath('//article'))==len(lock['papers'])
index=html.fromstring((s/'catalogue/index.html').read_text())
assert {x['slug'] for x in lock['papers']}==set(index.xpath('//a[@data-scope="paper"]/@data-slug'))
assert len({r['slug'] for r in rows})==len(rows)
for p in lock['papers']:
 pdf=s/'results'/p['slug']/p.get('rebuilt',Path(p['path']).name)
 assert hashlib.sha256(pdf.read_bytes()).hexdigest()==p.get('rebuild_sha256',p['sha256'])
 assert len(series.xpath('//a[@href=$href]',href='../results/'+p['slug']+'/index.html'))==2
print('Verified series, source hashes and index coverage.')

# Check both the related-work graph and completeness of the research notes.
lookup={r['slug']:r for r in rows}
for slug,row in lookup.items():
 related=row['related']
 assert len(related)==len(set(related)) and slug not in related and set(related)<=set(lookup)
 reached={slug}
 while True:
  more=reached|{t for n in reached for t in lookup[n]['related']}
  if more==reached:break
  reached=more
 assert len(reached)==len(lookup),slug
 if not row.get('series'):assert (s/'results'/slug/'note/index.html').exists()
assert len(urls)==len(set(urls))
print('Related links',sum(len(r['related']) for r in rows),'· all entries mutually reachable.')
