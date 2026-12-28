"""Versioned, comparable rational estimates for a single statement."""
from datetime import date
from fractions import Fraction
from html import escape
from pathlib import PurePosixPath
from urllib.parse import quote
import re
from typeset import render

# The paper, proof and checks in one edition must use the same immutable source.
PAPER = re.compile(r'https://github\.com/DevSingh05/math/blob/([0-9a-f]{40})/([\w.-]+)/[^?#]+\.pdf')
HEX = re.compile(r'\d{4}\.\d{5}v[1-9]\d*')


def prepare(record, history):
    config = record.get('tracked_bound')
    if not config:
        return
    series = []
    direction = config['direction']
    if direction not in ('lower', 'upper'):
        raise ValueError('Set the direction of the bound to lower or upper')
    if [v['date'] for v in history] != sorted(v['date'] for v in history):
        raise ValueError('History is out of chronological order')
    for event in history:
        if 'bound' not in event:
            if event['kind'] == 'paper' and series:
                raise ValueError('Record the bound for each subsequent paper edition')
            continue
        match = PAPER.fullmatch(event['url'])
        if event['kind'] != 'paper' or not match or match[2] != record['slug']:
            raise ValueError('Every bound needs a PDF pinned to this result')
        sha = match[1]
        b = event['bound']
        if not isinstance(b['value'],str) or not b['title'].strip():
            raise ValueError('Every edition needs a title and an exact value in text form')
        num = Fraction(b['value'])
        if any(x['pin'][:12] == sha[:12] for x in series):
            raise ValueError('Each revision needs a distinct source snapshot')
        if any(x['edition'] == b['edition'] for x in series):
            raise ValueError('Duplicate edition label')
        if not re.fullmatch(r'v[1-9]\d*', b['edition']):
            raise ValueError('Expected a numbered edition')
        if series and int(series[-1]['edition'][1:]) >= int(b['edition'][1:]):
            raise ValueError('Editions must be chronological')
        prior = series[-1]['value'] if series else None
        change = 'First bound'
        if prior is not None:
            delta = num - Fraction(prior)
            if direction == 'upper':
                delta = -delta
            if b.get('correction'):
                change = 'Correction'
            elif delta < 0:
                raise ValueError('A weaker estimate requires an explicit correction')
            elif delta == 0:
                change = 'Bound unchanged'
            else:
                change = 'Improved bound'
        # A nested edition keeps its proof and its checks in the same
        # directory as the PDF. An old root-level file must not be reused.
        paper_dir = PurePosixPath(event['url'].split('/'+record['slug']+'/',1)[1]).parent
        links = {}
        for field, label in [('proof','Proof'), ('checks','Verification')]:
            if field not in b:
                if field == 'proof':
                    raise ValueError('Missing proof path')
                continue
            path = PurePosixPath(b[field])
            if path.is_absolute() or '..' in path.parts or not path.parts:
                raise ValueError('Expected a path relative to this result')
            if not path.is_relative_to(paper_dir):
                raise ValueError('The proof and checks must belong to the PDF edition')
            if field=='proof' and path.suffix=='.lean':
                label='Lean proof'
            links[label] = event['url'].split('/'+record['slug']+'/',1)[0]+'/'+record['slug']+'/'+quote(str(path))
        if b.get('hexagon'):
            if not HEX.fullmatch(b['hexagon']):
                raise ValueError('Expected a versioned Hexagon record')
            if any(x['links'].get('Hexagon') == 'https://hexagonmath.org/'+b['hexagon'] for x in series):
                raise ValueError('The record already belongs to an earlier edition')
            links['Hexagon'] = 'https://hexagonmath.org/'+b['hexagon']
        series.append(dict(edition=b['edition'], date=event['date'], pin=sha,
                           value=b['value'], previous=prior, change=change,
                           pdf=event['url'], detail=event['detail'], links=links))
    if not series or series[-1]['pin'] != record['source_commit']:
        raise ValueError('The latest bound and the current proof source must agree')
    latest = series[-1]
    subdir = record.get('source_subdir','')
    if subdir and (not re.fullmatch(r'v[1-9]\d*',subdir) or subdir != latest['edition']
                   or '/'+record['slug']+'/'+subdir+'/' not in latest['pdf']):
        raise ValueError('The latest PDF must agree with the current source directory')
    if record.get('lean_link') and '/'+latest['pin']+'/' not in record['lean_link']:
        raise ValueError('The Lean source link is stale')
    if any(('/'+record['slug']+'/' in link['url']
            and link['url'].startswith('https://github.com/DevSingh05/math/')
            and '/'+latest['pin']+'/' not in link['url']) for link in record['links']):
        raise ValueError('A main proof or data link points to an older version')
    preprints = [a['url'] for a in record['links'] if a['url'].startswith('https://hexagonmath.org/')]
    if preprints != ([latest['links']['Hexagon']] if 'Hexagon' in latest['links'] else []):
        raise ValueError('The overview must point to the current preprint record')
    record['bound_versions'] = series


def by_pin(record, url):
    return next((v for v in record.get('bound_versions', []) if v['pdf'] == url), None)


def label(record, v):
    return f"{record['tracked_bound']['label']} {record['tracked_bound']['symbol']} = {v['value']}"


def keywords(record):
    return ' '.join(' '.join([label(record,v),v['edition'],v['date'],v['detail'],
                    date.fromisoformat(v['date']).strftime('%d %b %Y'),
                    v['links'].get('Hexagon','').split('/')[-1]])
                    for v in record.get('bound_versions', []))


def edition_index(record):
    """Show an edition-by-edition comparison with stable links on one overview."""
    versions = record.get('bound_versions', [])
    if len(versions) < 2:
        return ''
    rows=[]
    for v in reversed(versions):
        pin=v['pin'][:12]
        rows.append(f'<li><a class="edition-link" href="#rev-{pin}">'
                    f'<span>{escape(v["edition"])}</span> <strong>{escape(v["value"])}</strong></a>'
                    f'<a href="{escape(v["pdf"])}">PDF</a>'
                    f'<a href="editions/{pin}.bib" download>BibTeX</a></li>')
    return ('<nav class="edition-index" aria-label="Compare editions">'
            '<span>Compare editions</span><ol>'+''.join(rows)+'</ol></nav>')


def overview(record):
    if not record.get('bound_versions'):
        return ''
    config = record['tracked_bound']
    v = record['bound_versions'][-1]
    formula, = render(['$'+config['formula']+'$'])
    if not formula.startswith('<p><math') or formula.count('<math') != 1:
        raise ValueError('The bound must have a typeset formula')
    return (f'<div class="tracked-bound" id="bound"><div class="over">'
            f'{escape(label(record,v))} <a href="#rev-{v["pin"][:12]}">{v["edition"]}</a></div>'
            f'{formula}<p class="fine">{escape(config["explanation"])}</p>{edition_index(record)}</div>')


def revision(record, event):
    v = by_pin(record, event['url'])
    if not v:
        return '', ''
    change = v['value']
    if v['previous'] and v['previous'] != v['value']:
        change += f' (previously {v["previous"]})'
    heading = (f'<div class="bound-revision"><strong>{v["edition"]}</strong>'
               f' · {v["change"]} · {escape(record["tracked_bound"]["symbol"])} = {escape(change)}</div>')
    links = {**v['links'], 'BibTeX':f'editions/{v["pin"][:12]}.bib', 'Permalink':'#rev-'+v['pin'][:12]}
    nav = ' '.join(f'<a href="{escape(url)}">{key}</a>' for key,url in links.items())
    return heading, f'<div class="bound-links">{nav}</div>'


def update(record,event):
    v = by_pin(record,event['url'])
    if not v:
        return 'history', event['detail']
    extra = ''
    if v['previous'] and v['value'] != v['previous']:
        extra = f' (previously {v["previous"]})'
    return 'rev-'+v['pin'][:12], f'{v["edition"]} · {label(record,v)}{extra}. '+event['detail']
