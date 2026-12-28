from pathlib import Path
from lxml import html
from urllib.parse import urlsplit,unquote
import os,base64
from functools import lru_cache

@lru_cache(maxsize=None)
def anchors(path):
    return set(html.fromstring(path.read_text()).xpath('//*[@id]/@id'))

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
  if not f.is_file() or frag and frag not in anchors(f):broken.append((p.name,v))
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

# Verify the displayed subject, outcome, credits and scope against the source records.
import subprocess
from collections import Counter
records={p.stem: json.loads(p.read_text()) for p in (s.parent/'records').glob('*.json')}
cards={a.get('data-slug'):a for a in index.xpath('//a[@class="item"]')}
assert set(cards)==set(records)==set(lookup)
assert len({r['number'] for r in rows})==len(rows)
assert [r['number'] for r in rows]==sorted(r['number'] for r in rows)
editions=json.loads((s.parent/'edition-history.json').read_text())
ids=set()
for slug, row in lookup.items():
    item=cards[slug]
    record=records[slug]
    num=f"{row['number']:02d}"
    assert item.get('id')=='r'+num and item.get('data-num')==str(row['number'])
    assert item.get('data-topic').split('|')==row['subjects']
    for key in ('lean','result','method'):
        assert record[key]==row[key]==item.get('data-'+key)
    assert item.get('data-pdf')==str(int(row['pdf']))
    assert item.get('data-note')==str(int(row['has_note']))
    folder=s/'results'/slug
    page=html.fromstring((folder/'index.html').read_text())
    assert page.xpath('//a[@href=$url]',url='../../catalogue/index.html#r'+num)
    assert bool(row['pdf'])==bool(list(folder.glob('*.pdf')))
    bib=(folder/'citation.bib').read_text()
    assert page.get_element_by_id('bibtex').text_content()==bib
    assert page.xpath('//link[@rel="canonical"]/@href')[0] in bib
    assert page.xpath('//a[@download and @href="citation.bib"]')
    assert page.xpath('//*[@data-copy]/@data-copy')==['plain-citation','bibtex']
    assert page.xpath('//div[@class="review-line"]/a/@href')==['#verification']
    events=editions[slug]
    source_dates=[v['date'] for v in events if v['kind']!='catalogue']
    assert page.xpath('//div[@class="dates"]/span/time/@datetime')==[source_dates[0],source_dates[-1]]
    revisions=page.xpath('//ol[@class="revisions"]/li')
    assert len(revisions)==len(events)
    for node,event in zip(revisions,reversed(events)):
        assert node.xpath('./div/a/@href')==[event['url']]
        if 'bound' not in event:
            assert node.xpath('.//a/@href')==[event['url']]
            continue
        b=event['bound']
        pin=event['url'].split('/blob/')[1].split('/')[0]
        anchor='rev-'+pin[:12]
        assert node.get('id')==anchor
        assert b['value'] in node.text_content() and b['edition'] in node.text_content()
        assert b['value'] in item.get('data-key') and event['date'] in item.get('data-key')
        expected=['https://github.com/DevSingh05/math/blob/'+pin+'/'+slug+'/'+b[key]
                  for key in ('proof','checks') if key in b]
        if 'algebraic' in b:
            import bounds
            approx=bounds.decimal_prefix(b)
            expected.extend('https://github.com/DevSingh05/math/blob/'+pin+'/'+slug+'/'+b['algebraic'][key]
                            for key in ('formula','enclosure'))
            assert approx in node.text_content() and approx in item.get('data-key')
            if event==events[-1]:
                panel=page.get_element_by_id('bound')
                assert approx in panel.text_content() and approx in item.text_content()
                assert all(b['algebraic'][name] in panel.text_content() for name in ('lower','upper'))
                assert all(url in panel.xpath('.//a/@href') for url in expected[-2:])
        if b.get('hexagon'):
            expected.append('https://hexagonmath.org/'+b['hexagon'])
        citation='editions/'+pin[:12]+'.bib'
        expected.extend([citation,'#'+anchor])
        assert node.xpath('.//div[@class="bound-links"]/a/@href')==expected
        per_version=(folder/citation).read_text()
        assert pin in per_version and b['value'] in per_version and b['edition'] in per_version
        assert f'../results/{slug}/index.html#{anchor}' in (s/'history/index.html').read_text()
    if record.get('tracked_bound'):
        versions=row['bound_versions']
        assert len(versions)==sum('bound' in v for v in events)
        assert versions[-1]['pin']==record['source_commit']
        assert versions[-1]['value'] in page.get_element_by_id('bound').text_content()
        assert versions[-1]['value'] in item.text_content()
        assert page.get_element_by_id('bound').xpath('.//math')
        if record['tracked_bound'].get('format')=='note':
            assert not row['pdf'] and (folder/'note/index.html').is_file()
            for v in versions:
                assert v['source'].endswith('/'+v['edition']+'/README.md')
                assert v['pdf'].startswith(v['source'].rsplit('/',1)[0]+'/')
                assert v['pdf'] in page.xpath('//nav[@class="edition-index"]//a/@href')
                if v.get('positive_only'):
                    assert v['value']=='> 0' and v is versions[0]
                assert v['source'] in (folder/'editions'/(v['pin'][:12]+'.bib')).read_text()
            assert versions[-1]['source'] in page.xpath('//li[@id]/div/a/@href')
        else:
            reader=html.fromstring((folder/'read/index.html').read_text())
            assert reader.xpath('//meta[@name="citation_publication_date"]/@content')==[versions[0]['date'].replace('-','/')]
            assert len(versions)==1 or versions[-1]['edition'] in reader.xpath('//*[@class="byline"]')[0].text_content()
    assert len(page.xpath('//*[@id]'))==len(set(page.xpath('//*[@id]/@id'))),slug
    if row['pdf']:
        assert page.xpath('//details[@id="statements"]//a')
        # A result may also keep an earlier edition at its original URL.
        view = html.fromstring((folder/'read/index.html').read_text())
        current = (folder/'read'/view.xpath('//a[@id="view"]/@href')[0]).resolve()
        assert current.is_file() and current.parent == folder.resolve() and current.suffix == '.pdf'
        assert page.xpath('//meta[@name="citation_pdf_url"]/@content')[0].endswith('/'+current.name)
        if record.get('tracked_bound'):
            assert versions[-1]['pdf'].endswith('/'+current.name)
    else:
        assert page.xpath('//h2[@id="statement"]')
    if row['credit']:
        assert row['credit'] in page.get_element_by_id('plain-citation').text_content()
    assert row['pdf']==(folder/'read/index.html').is_file()
    assert row['has_note']==(folder/'note/index.html').exists()
    for node in (item,page):
        result=node.xpath('.//span[starts-with(@class,"finding ")]')[0]
        assert result.text_content().strip().startswith(row['outcome']) and len(result)==0
    assert bool(row['credit'])==(row['scope']=='prior')
    if row['credit']:
        assert row['credit'] in item.text_content() and row['credit'] in page.text_content()
    if row['lean']!='none':
        assert row['lean_scope'] in page.text_content()
        assert page.xpath('//a[@href=$link]',link=row['lean_link']),slug
    children=sorted((folder/'note').glob('*/**/index.html'))
    assert len(children)==row['supplements']
    for i,f in enumerate(children,1):
        suffix=f'{num}.{i:02d}'
        assert suffix not in ids
        ids.add(suffix)
        assert 'Supplement '+suffix in f.read_text()
        assert '>'+suffix+'<' in (folder/'note/index.html').read_text()
scripts=set()
for f in s.rglob('*.html'):
    src=f.read_text()
    assert '↗' not in src and '✗' not in src and '❌' not in src, f
    doc=html.fromstring(src)
    assert len(doc.xpath('//h1'))==1
    if f.parent.name == 'read' and f.parent.parent.name in lookup:
        assert doc.xpath('//script/@src') == ['../../../reader/paper.js']
        assert doc.xpath('//nav[@id="contents"]/a') and doc.xpath('//math')
        assert doc.xpath('//a[@class="download"]/@href') == doc.xpath('//a[@id="view"]/@href')
        assert not doc.xpath('//merror')
        pdf = f.parent/doc.xpath('//a[@id="view"]/@href')[0]
        raw = (f.parent/'local-pdf.js').read_text().strip()
        assert raw.startswith('window.paperBytes="') and raw.endswith('";')
        assert base64.b64decode(raw.split('"')[1],validate=True) == pdf.read_bytes()
        assert len(doc.xpath('//math[@display="block"]')) == len(doc.xpath('//span[@class="formula"]'))
        for asset in doc.xpath('//img/@src|//script/@src'):
            assert (f.parent/asset).is_file(), asset
        assert len(doc.xpath('//*[@id]')) == len(set(doc.xpath('//*[@id]/@id')))
        assert len(doc.xpath('//nav[@id="contents"]/a')) == len(doc.xpath('//*[@data-page]'))
    elif f.parent.parent==s/'results':
        assert doc.xpath('//script/@src')==['../../citation.js']
    else:
        assert not doc.xpath('//script[@src]')
    scripts.update(doc.xpath('//script/text()'))
for asset in [s/'citation.js', *(s/'reader').glob('*.js')]:
    subprocess.run(['node','--check', str(asset)], check=True)
for script in scripts:
    subprocess.run(['node','--check'],input=script,text=True,check=True)
print('Numbered supplements:',len(ids),'· outcomes:',dict(Counter(r['result'] for r in rows)))
print('Lean coverage:',dict(Counter(r['lean'] for r in rows)), '· scripts checked:',len(scripts))
