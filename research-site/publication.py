"""Dated public source snapshots and links to exact statements."""
from datetime import date
import bounds
from html import escape
from pathlib import Path
import json
import re

from lxml import html

HISTORY = json.loads(Path(__file__).with_name('edition-history.json').read_text())
KINDS = {'paper': 'PDF', 'source': 'Source', 'catalogue': 'Site'}
PIN = re.compile(r'https://github\.com/DevSingh05/[\w.-]+/(?:blob|tree|commit)/([0-9a-f]{40})(?:/[^ ]*)?')


def stamp(day):
    label = date.fromisoformat(day).strftime('%d %b %Y').lstrip('0')
    return f'<time datetime="{day}">{label}</time>'


def snapshots(slug):
    events = HISTORY[slug]
    assert [v['date'] for v in events] == sorted(v['date'] for v in events), slug
    assert len({v['url'] for v in events}) == len(events)
    for v in events:
        assert v['kind'] in KINDS and v['detail'] and PIN.fullmatch(v['url']), slug
        date.fromisoformat(v['date'])
    return [v for v in events if v['kind'] != 'catalogue']


def tex(text):
    text = re.sub(r'([&%#_$])', r'\\\1', text)
    for src, dest in [('ω = 9/4', r'$\omega = 9/4$'), ('ⁿ', '$^n$'), ('ᵏ', '$^k$'),
                      ('−', '$-$'), ('’', "'"), ('‑', '-'), ('ě', r'\v{e}'),
                      ('š', r'\v{s}'), ('ő', r'\H{o}')]:
        text = text.replace(src, dest)
    return text


def citation(r, url, title):
    slug = r['slug']
    versions = snapshots(slug)
    first, current = versions[0]['date'], versions[-1]
    day = current['date']
    pin = PIN.fullmatch(current['url'])[1]
    kind = 'Preprint' if r['pdf'] else 'Research note'
    key = r.get('paper', {}).get('bib_key') or 'Singh' + first[:4] + ''.join(
        s.title() for s in re.split(r'[-.]', slug))
    credit = ('Earlier result by ' + r['earlier_by'] + '.' if r.get('earlier_by')
              else r.get('overlap', ''))
    role = '' if r['pdf'] else ' (curator)'
    fields = dict(author='Singh, Dev Pratap' if r['pdf'] else '{Dev Pratap Singh (curator)}',
                  title='{' + tex(title) + '}', year=day[:4], howpublished=kind, url=url,
                  note=tex(f"Revision {day} ({pin[:12]}). {credit}".strip()),
                  version=pin, relatedurl=current['url'])
    bib = '@misc{' + key + ',\n' + ',\n'.join(
        f'  {name} = {{{value}}}' for name, value in fields.items()) + '\n}\n'
    tags = dict(citation_title=title, citation_publication_date=first.replace('-', '/'),
                citation_abstract_html_url=url)
    if r['pdf']:
        tags['citation_author'] = 'Dev Pratap Singh'
        tags['citation_pdf_url'] = url + (r['tensor']['file'] if 'tensor' in r else r['local_pdf'])
    meta = ''.join(f'<meta name="{k}" content="{escape(v)}">' for k, v in tags.items())
    meta += '<script defer src="../../citation.js"></script>'
    plain = f'Dev Pratap Singh{role}. “{title}” {kind}, {day}. {credit} {url} (revision {pin[:12]})'.replace('  ', ' ')
    panel = f'''<section class="edition" aria-label="Publication details">
 <div class="dates"><span>First recorded{stamp(first)}</span>
 <span>Latest revision{stamp(day)}</span>
 <a href="#history">Version history</a></div>
 <details id="cite"><summary>Cite this work</summary>
 <div class="citation-content">
 <p id="plain-citation">{escape(plain)}</p>
 <button hidden data-copy="plain-citation">Copy citation</button>
 <pre id="bibtex">{escape(bib)}</pre>
 <div class="cite-actions"><button hidden data-copy="bibtex">Copy BibTeX</button>
 <a download="{slug}.bib" href="citation.bib">Download BibTeX</a>
 <a href="{escape(current['url'])}">Revision on GitHub</a></div>
 <span role="status" aria-live="polite"></span></div></details>
 <div class="review-line">{kind} · {escape(r.get('review_status', 'No journal peer review recorded'))} · <a href="#verification">Verification</a></div>
 </section>'''
    return panel, meta, bib


def history(r):
    slug = r['slug']
    current = snapshots(slug)[-1]
    rows = []
    for v in reversed(HISTORY[slug]):
        url = v['url']
        sha = PIN.fullmatch(url)[1]
        bound_line, bound_nav = bounds.revision(r, v)
        badge = ' · Latest revision' if v == current else ''
        rows.append(f'''<li id="rev-{sha[:12]}">{stamp(v['date'])}
 <div>{bound_line}<a href="{escape(url)}">{KINDS[v['kind']]} <code>{sha[:10]}</code></a>{badge}
 <p>{escape(v['detail'])}</p>{bound_nav}</div></li>''')
    return '''<h2 id="history">Version history</h2>
 <p class="fine">Selected source revisions and site updates, dated by Git commit. <a href="../../about/index.html#versions">About these dates</a></p>
 <ol class="revisions">''' + ''.join(rows) + '</ol>'


def statements(path):
    """Keep each statement with its hypotheses, notation and proof in the reader."""
    doc = html.parse(str(path))
    items = []
    for section in doc.xpath('//section[@class="statement"]'):
        heads = section.xpath('./p[1]/strong[1]')
        if not heads:
            continue
        title = heads[0].text_content().strip().rstrip('.')
        if not title.startswith(('Theorem ', 'Conjecture ', 'Corollary ', 'Proposition ')):
            continue
        ident = section.attrib['id']
        assert re.fullmatch(r'statement-[A-Z0-9-]+', ident)
        items.append(f'<li><a href="read/index.html#{ident}">{escape(title)}</a></li>')
    assert items, path
    return ('<details class="statements" id="statements"><summary>Exact statements in the paper</summary>'
            '<ul>' + ''.join(items) + '</ul></details>')


def edition_citation(r, v):
    """Cite the archived paper and proof, even after the landing page advances."""
    day = v['date']
    item = next(e for e in HISTORY[r['slug']] if e['url'] == v.get('source',v['pdf']))
    title = item['bound']['title']
    record = v['links'].get('Hexagon')
    key = 'Singh'+day[:4]+''.join(x.title() for x in r['slug'].split('-'))+v['edition']
    label = bounds.label(r,v)
    if 'algebraic' in v:
        label = label.replace(' ≈ ', ' approximately ').replace('…', '')
    fields = dict(author='Singh, Dev Pratap', title='{'+tex(title)+'}', year=day[:4],
                  howpublished='Hexagon preprint '+record.split('/')[-1] if record else 'Preprint',
                  url=record or v['pdf'], version=v['edition'], relatedurl=v['pdf'],
                  note=tex(label+'. Source revision '+v['pin']+'.'))
    if bounds.note_history(r):
        fields.update(author='{Dev Pratap Singh (curator)}',howpublished='Research note',
                      url=v['source'],relatedurl=v['pdf'])
    return '@misc{'+key+',\n'+',\n'.join(
        f'  {name} = {{{value}}}' for name,value in fields.items())+'\n}\n'
