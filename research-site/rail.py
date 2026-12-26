"""A side index for result and note pages: the entry's pages, its supporting notes and the sections of this page."""
from html import escape, unescape
import posixpath, re

HEAD = re.compile(r'<h([23])((?:\s[^>]*)?)>(.*?)</h\1>', re.S)
SUPPORT = re.compile(r'<details class="contents"><summary>Supporting notes?(?: \(\d+\))?</summary>(.*?)</details>', re.S)
ITEM = re.compile(r'<a href="([^"]+)"><span class="num">([^<]+)</span> (.*?)</a>', re.S)
supporting = {}

SPY = '''<script>
(()=>{
 const links=[...document.querySelectorAll('.rail a[href^="#"]')];
 const heads=links.map(a=>document.getElementById(decodeURIComponent(a.hash.slice(1))));
 if(!links.length)return;
 const mark=()=>{
  let now=-1;
  heads.forEach((h,i)=>{if(h&&h.getBoundingClientRect().top<150)now=i});
  links.forEach((a,i)=>a.classList.toggle('here',i===now));
 };
 addEventListener('scroll',mark,{passive:true});mark();
})();
</script>'''


def _text(fragment):
    fragment = re.sub(r'<annotation\b.*?</annotation>', '', fragment, flags=re.S)
    return ' '.join(unescape(re.sub(r'<[^>]+>', '', fragment)).split())


def build(path, body, r, number, pdf):
    """Return the page body with heading anchors and the side index in front."""
    back = '../' * path.count('/')
    base = f'results/{r["slug"]}/'
    note = base + 'note/'
    here = lambda target: path == target
    def link(target, label, file='index.html', extra=''):
        current = ' aria-current="page"' if here(target) and file == 'index.html' else ''
        return f'<a{current}{extra} href="{back}{target}{file}">{label}</a>'

    rows = [f'<p>Entry {number}</p>', link(base, 'Overview')]
    if pdf:
        rows.append(link(base, 'Read online', 'read/index.html'))
        rows.append(link(base, 'Paper (PDF)', 'read/index.html#pdf'))
    if r['has_note']:
        rows.append(link(note, 'Research note' if pdf else 'Note'))
    if path.startswith(note) and path != note:
        label = re.search(r'<div class="note-label">(Supplement [^<]+)</div>', body)
        rows.append(f'<a aria-current="page" href="#content">{label.group(1) if label else "Supporting note"}</a>')

    if path == note:
        found = SUPPORT.search(body)
        if found:
            body = body.replace('<details class="contents"><summary>Supporting note', '<details class="contents" id="supporting"><summary>Supporting note', 1)
            supporting[r['slug']] = [(posixpath.normpath(posixpath.join(note, href)), num, _text(title)) for href, num, title in ITEM.findall(found.group(1))]
    notes = supporting.get(r['slug'], []) if path in (base, note) else []
    if notes:
        rows.append(f'<p>Supporting notes</p>')
        if len(notes) <= 6:
            rows += [f'<a href="{back}{target}"><span class="num">{escape(num)}</span> {escape(title)}</a>' for target, num, title in notes]
        else:
            rows.append(f'<a href="{back}{note}index.html#supporting">All {len(notes)} supporting notes</a>')

    used = set(re.findall(r'\sid="([^"]+)"', body))
    heads = []
    def anchor(match):
        level, attrs, inner = match.groups()
        label = _text(inner)
        got = re.search(r'\sid="([^"]+)"', attrs)
        if got:
            ident = unescape(got.group(1))
        else:
            stem = re.sub(r'[^a-z0-9]+', '-', label.lower()).strip('-') or 'section'
            ident, n = stem, 2
            while ident in used:
                ident, n = f'{stem}-{n}', n + 1
            used.add(ident)
            attrs += f' id="{escape(ident)}"'
        heads.append((level, ident, label))
        return f'<h{level}{attrs}>{inner}</h{level}>'
    body = HEAD.sub(anchor, body)
    if sum(level == '2' for level, _, _ in heads) + sum(level == '3' for level, _, _ in heads) > 18:
        heads = [h for h in heads if h[0] == '2']
    if len(heads) >= 2:
        rows.append('<p>On this page</p>')
        rows += [f'<a{" class=\"sub\"" if level == "3" else ""} href="#{escape(ident)}">{escape(label)}</a>' for level, ident, label in heads]
    return f'<nav class="rail" aria-label="Page index"><div>{"".join(rows)}</div></nav>{body}' + (SPY if len(heads) >= 2 else '')
