"""Versioned estimates, with exact fractions or certified open intervals."""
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


NOTE = re.compile(r'https://github\.com/DevSingh05/math/blob/([0-9a-f]{40})/([\w.-]+)/(v[1-9]\d*)/README\.md')


def note_history(record):
    return record.get('tracked_bound',{}).get('format')=='note'


def interval(bound):
    """A rational denotes a point. The endpoints for an algebraic value are open."""
    if bound.get('positive_only'):
        raise ValueError('A qualitative result has no numerical interval')
    if 'algebraic' not in bound:
        point = Fraction(bound['value'])
        return point,point
    data = bound['algebraic']
    if (not isinstance(data,dict) or not all(isinstance(data.get(k),str) and data[k].strip()
            for k in ('lower','upper','formula','enclosure'))):
        raise ValueError('Supply exact endpoint strings, a formula and its enclosure proof')
    if not re.fullmatch(r'[A-Za-z][A-Za-z0-9_]*\*?',bound['value']):
        raise ValueError('Use a symbol for the exact algebraic value')
    if 'statement' in data and not re.fullmatch(r'\d+(?:\.\d+)*',data['statement']):
        raise ValueError('Use the numbered theorem in the reader')
    lo, hi = Fraction(data['lower']), Fraction(data['upper'])
    if not lo < hi:
        raise ValueError('The enclosure must have increasing endpoints')
    return lo,hi


def decimal_prefix(bound):
    """Prove that the entire open interval has the displayed decimal prefix."""
    digits = bound['algebraic'].get('digits')
    if type(digits) is not int or not 1 <= digits <= 30:
        raise ValueError('Select 1 to 30 decimal places for the approximation')
    lo,hi = interval(bound)
    sign = ''
    if hi <= 0:
        lo,hi,sign = -hi,-lo,'−'
    factor = 10**digits
    prefix = lo*factor//1
    if lo < 0 or hi*factor > prefix+1:
        raise ValueError('The enclosure does not certify the displayed digits')
    whole,part = divmod(prefix,factor)
    return f'{sign}{whole}.{part:0{digits}d}…'


def compare(left,right):
    """Compare only separated enclosures or rational points, never rounded text."""
    a,b = interval(left)
    c,d = interval(right)
    if a == b == c == d:
        return 0
    if a >= d:
        return 1
    if b <= c:
        return -1
    raise ValueError('Overlapping enclosures do not establish an ordering')


def prepare(record, history):
    config = record.get('tracked_bound')
    if not config:
        return
    series = []
    direction = config['direction']
    note = note_history(record)
    if direction not in ('lower', 'upper'):
        raise ValueError('Set the direction of the bound to lower or upper')
    if [v['date'] for v in history] != sorted(v['date'] for v in history):
        raise ValueError('History is out of chronological order')
    for event in history:
        if 'bound' not in event:
            if event['kind'] == ('source' if note else 'paper') and series:
                raise ValueError('Record the bound for each subsequent paper edition')
            continue
        b = event['bound']
        match = (NOTE if note else PAPER).fullmatch(event['url'])
        if event['kind'] != ('source' if note else 'paper') or not match or match[2] != record['slug']:
            raise ValueError('Each bound requires a pinned edition of this result')
        sha = match[1]
        pdf = event['url']
        if note:
            summary = b.get('summary','')
            if match[3] != b['edition'] or not re.fullmatch(r'[A-Za-z0-9_.-]+\.pdf',summary):
                raise ValueError('Use the edition README and a PDF in its directory')
            pdf = event['url'].rsplit('/',1)[0]+'/'+summary
        if not isinstance(b['value'],str) or not b['title'].strip():
            raise ValueError('Every edition needs a title and an exact value in text form')
        qualitative = b.get('positive_only',False)
        if qualitative:
            if not note or direction!='lower' or series or b['value']!='> 0' or 'algebraic' in b:
                raise ValueError('Only an initial strictly positive lower result can be qualitative')
        else:
            interval(b)
        algebraic = 'algebraic' in b
        extra = (dict(algebraic=dict(b['algebraic']), approximation=decimal_prefix(b))
                 if algebraic else {})
        if any(x['pin'][:12] == sha[:12] for x in series):
            raise ValueError('Each revision needs a distinct source snapshot')
        if any(x['edition'] == b['edition'] for x in series):
            raise ValueError('Duplicate edition label')
        if not re.fullmatch(r'v[1-9]\d*', b['edition']):
            raise ValueError('Expected a numbered edition')
        if series and int(series[-1]['edition'][1:]) >= int(b['edition'][1:]):
            raise ValueError('Editions must be chronological')
        if note:
            extra['source'] = event['url']
            if qualitative:
                extra['positive_only'] = True
        prior = series[-1]['value'] if series else None
        change = 'First bound'
        if qualitative:
            change = 'Strict positivity'
        elif series and series[-1].get('positive_only'):
            if interval(b)[0] <= 0:
                raise ValueError('The explicit excess must be strictly positive')
            change = 'First explicit bound'
        elif prior is not None:
            delta = compare(b,series[-1])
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
        resources = [(b,'proof','Proof'), (b,'checks','Verification')]
        if algebraic:
            resources += [(b['algebraic'],'formula','Exact formula'),
                          (b['algebraic'],'enclosure','Enclosure proof')]
        for source,field,label in resources:
            if field not in source:
                if field == 'proof':
                    raise ValueError('Missing proof path')
                continue
            path = PurePosixPath(source[field])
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
                           pdf=pdf, detail=event['detail'], links=links, **extra))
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
    return next((v for v in record.get('bound_versions', []) if v.get('source',v['pdf']) == url), None)


def quantity(record,v):
    if v.get('positive_only'):
        return record['tracked_bound']['symbol']+' > 0'
    if 'algebraic' in v:
        return f"{v['value']} ≈ {v['approximation']}"
    return f"{record['tracked_bound']['symbol']} = {v['value']}"


def label(record, v):
    name = v.get('algebraic',{}).get('label',record['tracked_bound']['label'])
    return f"{name} {quantity(record,v)}"


def keywords(record):
    return ' '.join(' '.join([label(record,v),v['edition'],v['date'],v['detail'],
                    date.fromisoformat(v['date']).strftime('%d %b %Y'),
                    v['links'].get('Hexagon','').split('/')[-1]] +
                    ([v['algebraic']['lower'],v['algebraic']['upper']] if 'algebraic' in v else []))
                    for v in record.get('bound_versions', []))


def edition_index(record):
    """Show an edition-by-edition comparison with stable links on one overview."""
    versions = record.get('bound_versions', [])
    if len(versions) < 2:
        return ''
    rows=[]
    for v in reversed(versions):
        pin=v['pin'][:12]
        display = quantity(record,v) if 'algebraic' in v or note_history(record) else v['value']
        rows.append(f'<li><a class="edition-link" href="#rev-{pin}">'
                    f'<span>{escape(v["edition"])}</span> <strong>{escape(display)}</strong></a>'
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
    exact = ''
    if 'algebraic' in v:
        data = v['algebraic']
        lo,hi = escape(data['lower']),escape(data['upper'])
        statement = data.get('statement')
        theorem = (f'<a href="read/index.html#statement-{statement.replace(".","-")}">Theorem {statement}</a> · '
                   if statement else '')
        exact = (f'<p class="fine">{theorem}<a href="{escape(v["links"]["Exact formula"])}">Exact formula</a>'
                 f' · <a href="{escape(v["links"]["Enclosure proof"])}">Enclosure proof</a></p>'
                 f'<p class="fine">{lo} &lt; {escape(v["value"])} &lt; {hi}</p>')
    return (f'<div class="tracked-bound" id="bound"><div class="over">'
            f'{escape(label(record,v))} <a href="#rev-{v["pin"][:12]}">{v["edition"]}</a></div>'
            f'{formula}<p class="fine">{escape(config["explanation"])}</p>{exact}{edition_index(record)}</div>')


def previous_text(record,v):
    if note_history(record) and v.get('previous')=='> 0':
        return 'positive, unspecified'
    return v['previous']


def revision(record, event):
    v = by_pin(record, event['url'])
    if not v:
        return '', ''
    change = quantity(record,v)
    if v['previous'] and v['previous'] != v['value']:
        change += f' (previously {previous_text(record,v)})'
    heading = (f'<div class="bound-revision"><strong>{v["edition"]}</strong>'
               f' · {v["change"]} · {escape(change)}</div>')
    links = {**v['links'], 'BibTeX':f'editions/{v["pin"][:12]}.bib', 'Permalink':'#rev-'+v['pin'][:12]}
    nav = ' '.join(f'<a href="{escape(url)}">{key}</a>' for key,url in links.items())
    archived = record.get('edition_files',{}).get(v['edition'],[])
    supplement = ''
    if archived:
        parts = []
        for item in archived:
            path = PurePosixPath(item['file'])
            if path.is_absolute() or '..' in path.parts or path.parent != PurePosixPath('.'):
                raise ValueError('Expected the name of an archived supplement')
            url = v['pdf'].rsplit('/',1)[0]+'/'+quote(str(path))
            parts.append(f'<a href="{escape(url)}">{escape(item["label"])}</a>')
        supplement = '<p class="fine">'+' · '.join(parts)+'</p>'
    return heading, f'<div class="bound-links">{nav}</div>'+supplement


def update(record,event):
    v = by_pin(record,event['url'])
    if not v:
        return 'history', event['detail']
    extra = ''
    if v['previous'] and v['value'] != v['previous']:
        extra = f' (previously {previous_text(record,v)})'
    return 'rev-'+v['pin'][:12], f'{v["edition"]} · {label(record,v)}{extra}. '+event['detail']
