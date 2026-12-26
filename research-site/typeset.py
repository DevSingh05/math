"""Typeset the formulas on result pages without changing what they say.

typeset.json lists, for each record, pieces of the published text and the same
pieces with formulas marked as TeX. Pandoc turns the marked formulas into MathML.
Every typeset field is then compared with the original text, symbol by symbol,
and the build stops if anything other than layout differs.
"""
from html import escape, unescape
import json, re, subprocess, unicodedata
from lxml import html

FIELDS = dict(label='label', value='value_html', note='note_html', summary='summary_html')
MATH = re.compile(r'\$([^$]+)\$')
# Layout-only differences between the linear text and the typeset formula.
SAME = {'−': '-', '⋅': '·', '∶': ':', '∣': '|', '∑': 'Σ', 'ϕ': 'φ', 'ϵ': 'ε', '∥': '‖', '≽': '⪰', '′': "'", '~': '∼'}
DROP = set('/⁄()√^˜̃⁡⁢⁣⁤')


def linear(text):
    text = unicodedata.normalize('NFKC', unescape(text))
    return ''.join(SAME.get(c, c) for c in text if not c.isspace() and c not in DROP)


def visible(fragment):
    node = html.fragment_fromstring(fragment, create_parent='div')
    return ''.join(node.xpath('.//text()[not(ancestor::annotation)]'))


def mark(text, pairs, where):
    """Replace each listed piece outside formulas that are already marked."""
    for old, new in pairs:
        parts = re.split(r'(\$[^$]+\$)', text)
        hits = 0
        for i in range(0, len(parts), 2):
            hits += parts[i].count(old)
            parts[i] = parts[i].replace(old, new)
        if not hits:
            raise ValueError(f'{where}: text not found: {old!r}')
        text = ''.join(parts)
    return text


def render(sources):
    """One Pandoc run for every formula and abstract."""
    doc = '\n\n'.join(f'<!-- {i} -->\n\n{s}' for i, s in enumerate(sources))
    out = subprocess.run(['pandoc', '--from=markdown+tex_math_dollars-smart', '--to=html5', '--mathml', '--wrap=none', '--fail-if-warnings'],
                         text=True, input=doc, capture_output=True)
    if out.returncode:
        raise ValueError(out.stderr)
    chunks = re.split(r'<!-- \d+ -->', out.stdout)[1:]
    assert len(chunks) == len(sources)
    return [c.strip() for c in chunks]


def prepare(root, rows):
    data = json.loads((root / 'typeset.json').read_text())
    by_slug = {r['slug']: r for r in rows}
    assert set(data) <= set(by_slug), set(data) - set(by_slug)
    marked, formulas, abstracts = [], [], []
    for slug, fields in data.items():
        r = by_slug[slug]
        for name, pairs in fields.items():
            if name == 'abstract':
                abstracts.append((r, pairs))
                continue
            original = r[FIELDS[name]]
            if name == 'label':
                original = escape(original)
                pairs = [(escape(a), b) for a, b in pairs]
            text = mark(original, pairs, f'{slug}.{name}')
            marked.append((r, name, original, text))
            for tex in MATH.findall(text):
                formulas.append(('\\displaystyle ' if name == 'value' else '') + unescape(tex))
    formulas = list(dict.fromkeys(formulas))
    done = render([f'${f}$' for f in formulas] + [a for _, a in abstracts])
    mathml = {}
    for f, chunk in zip(formulas, done):
        found = re.fullmatch(r'<p>(<math.*</math>)</p>', chunk, re.S)
        assert found, (f, chunk)
        mathml[f] = found.group(1)
    for r, name, original, text in marked:
        typeset = MATH.sub(lambda m: mathml[('\\displaystyle ' if name == 'value' else '') + unescape(m.group(1))], text)
        before, after = linear(visible(original)), linear(visible(typeset))
        if before != after:
            raise ValueError(f'{r["slug"]}.{name}: typesetting changed the text\n  {before}\n  {after}')
        r['typeset_' + name] = typeset
    for (r, _), chunk in zip(abstracts, done[len(formulas):]):
        r['abstract_typeset'] = chunk
    return len(formulas)
