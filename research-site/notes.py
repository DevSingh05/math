"""Build research notes from GitHub Markdown, following only linked supplements."""
from html import escape
from pathlib import Path, PurePosixPath
from urllib.parse import quote, unquote, urlsplit
import posixpath
import re
from collections import defaultdict
import subprocess

from lxml import html

# Pandoc 3.8 deprecated --no-highlight. Keep real warnings fatal.
HIGHLIGHT_OFF = ('--syntax-highlighting=none'
                 if '--syntax-highlighting' in subprocess.check_output(['pandoc','--help'], text=True)
                 else '--no-highlight')

REPO = 'https://github.com/DevSingh05/math'
# Three pre-consolidation references in the original Markdown refer to moved notes.
MOVED = {
    'arxiv-2205.06033/STATUS.md': 'arxiv-2205.06033/README.md',
    'oeis-a330445/STATUS.md': 'oeis-a330445/README.md',
    'arxiv-2209.09843/mahler/FiveExchange.md': 'arxiv-2209.09843/FiveExchange.md',
}


def _convert(f):
    # Adapt unsupported TeX spacing/typeface controls to Pandoc without changing
    # the source documents or replacing the mathematical statements.
    md = f.read_text(encoding='utf-8')
    md = re.sub(r'\{\\rm ([a-zA-Z]+)\}', r'{\\mathrm{\1}}', md)
    md = md.replace(r'\Bigm|', r'\mid').replace(r'\Bigl(', r'\left(').replace(r'\Bigr)', r'\right)')
    def convert(source):
        return subprocess.run([
            'pandoc', '--from=gfm+tex_math_dollars-raw_html', '--to=html5',
            '--mathml', '--wrap=none', '--fail-if-warnings', HIGHLIGHT_OFF,
        ], text=True, input=source, capture_output=True)

    process = convert(md)
    if process.returncode and r'unexpected control sequence \tag' in process.stderr:
        # Some texmath versions reject a trailing tag on a display.
        # Keep its printed number and leave the original Markdown untouched.
        source = re.sub(r'\\tag\{(\d+)\}(?=\s*\$\$)', r'\\qquad (\1)', md)
        process = convert(source)
    if process.returncode:
        raise ValueError(f'{f}\n{process.stderr}')
    doc = html.fragment_fromstring(process.stdout, create_parent='article')
    if len(doc.xpath('./h1')) != 1:
        raise ValueError(f'Expected one title in {f}')
    for el in doc.iter():
        if el.tag in ('script', 'iframe', 'style', 'object', 'embed', 'form', 'base'):
            raise ValueError(f'Unsupported element in {f}')
        if any(key.startswith('on') or key in ('src', 'srcset', 'srcdoc', 'xlink:href')
               for key in el.attrib):
            raise ValueError(f'Unsupported attribute in {f}')
    return doc


def _relative(here, target):
    return posixpath.relpath(target + 'index.html', here)


def _section_list(doc):
    """Give long arguments a compact navigable outline."""
    heads = doc.xpath('./h2[@id]')
    if len(heads) < 3:
        return
    rows = []
    for head in heads:
        # Drop the hidden TeX annotation to avoid reading each symbol twice.
        label = ''.join(head.xpath('.//text()[not(ancestor::annotation)]')).strip()
        rows.append(f'<li><a href="#{escape(head.get("id"))}">{escape(label)}</a></li>')
    outline = '<details class="contents sections"><summary>Sections in this note</summary><ul>' + ''.join(rows) + '</ul></details>'
    doc.find('h1').addnext(html.fragment_fromstring(outline))


def _supplement_list(main, docs, identifiers):
    """Make even deeply nested appendices reachable from their main note."""
    groups = defaultdict(list)
    for src, path, title in docs:
        folder = PurePosixPath(src).parent.parts[1:]
        group = ' · '.join(part.title() for part in folder) if folder else 'Main arguments'
        groups[group].append(f'<li><a href="{_relative(main, path)}"><span class="num">{identifiers[path]}</span> {escape(title)}</a></li>')
    items = []
    for group in sorted(groups, key=lambda g: (g != 'Main arguments', g)):
        if len(groups) > 1:
            items.append(f'<strong>{escape(group)}</strong>')
        items.append('<ul>' + ''.join(sorted(groups[group])) + '</ul>')
    title = 'Supporting note' if len(docs) == 1 else f'Supporting notes ({len(docs)})'
    return f'<details class="contents"><summary>{title}</summary>' + ''.join(items) + '</details>'


def render_note(r, source, rev, page, route):
    """Build the root README and the Markdown supplements reachable from it.

    route(record) returns a directory ending in '/'. page writes its index.html.
    Non-document files such as scripts and formal statements use immutable URLs.
    """
    slug = r['slug']
    if not re.fullmatch('[a-z0-9][a-z0-9.-]*', slug) or not re.fullmatch('[0-9a-f]{40}', rev):
        raise ValueError('Invalid research slug or source revision')
    source = Path(source).resolve()
    source_root = PurePosixPath(slug) / r.get('source_subdir', '')
    root = (source_root/'README.md').as_posix()
    main = route(r) + 'note/'
    pending = {root: main}
    routes = {main: root}
    done = set()
    supplements = []
    children = {}
    while pending:
        src, here = pending.popitem()
        if src in done:
            continue
        f = (source / src).resolve()
        if not f.is_relative_to(source / source_root) or not f.is_file():
            raise ValueError(f'Invalid Markdown source {src}')
        doc = _convert(f)
        if src == root and slug == 'progression-structures':
            doc.find('h1').addnext(html.fragment_fromstring(
                '<p><strong>Update.</strong> The <a href="further/README.md">four new notes</a> extend the results below to longer blocks and unequal eight-letter replacements. The <a href="https://devsingh05.github.io/math/progression-discrepancy/v4/Chords.pdf">fourth edition</a> now gives the general multiplier 1.25661. The original collection follows.</p>'))
            doc.find('h1').addnext(html.fragment_fromstring(
                '<p><strong>Methods.</strong> <a href="methods/README.md">What pairwise comparisons miss</a> looks at the limits of the numerical bound and a different way to predict the next sign.</p>'))
            doc.find('h1').addnext(html.fragment_fromstring(
                '<p><strong>New proof.</strong> <a href="overlap/README.md">What changes when every step goes up by one?</a> A one-step shift can change how many sign words satisfy the square-root bound.</p>'))
            doc.find('h1').addnext(html.fragment_fromstring(
                '<p><strong>Two further results.</strong> <a href="equal-eight/README.md">Eight letters in every replacement</a> completes the three-letter case through length eight. <a href="adjacent/README.md">Neighbouring steps</a> bounds how often two consecutive steps can both have small discrepancy under a positive entropy assumption.</p>'))
            doc.find('h1').addnext(html.fragment_fromstring(
                '<p><strong>Exact threshold.</strong> <a href="joint/README.md">Two neighbouring steps</a> removes the previous iterated logarithm at positive entropy. <a href="joint/Zero.md">Three new tests</a> address signings with zero entropy.</p>'))
            doc.find('h1').addnext(html.fragment_fromstring(
                '<p><strong>Individual signings.</strong> <a href="individual/README.md">New proofs without a positive entropy assumption</a> cover every common power-of-two length on three letters, changing rules and Gaussian sign codings.</p>'))
            doc.find('h1').addnext(html.fragment_fromstring(
                '<p><strong>29 December.</strong> <a href="rigidity/README.md">Can the prime factors of a position predict its sign?</a> The new proofs concern multiplicative rules and short recurrences. The <a href="https://devsingh05.github.io/math/results/progression-discrepancy/read/#statement-7">fifth edition</a> raises the general multiplier to 1.256618.</p>'))
            doc.find('h1').addnext(html.fragment_fromstring(
                '<p><strong>Digits and clocks.</strong> <a href="digits/README.md">What can the digits tell us about the signs?</a> The new proofs test predictions based on pairs of digits and rule out constructions with several growth rates.</p>'))
            doc.find('h1').addnext(html.fragment_fromstring(
                '<p><strong>All sixteen signs.</strong> <a href="cubes/README.md">What was hiding in the sixteenth sign?</a> The new papers give the full distribution on random binary cubes and a separate result for ordinary progressions.</p>'))
            doc.find('h1').addnext(html.fragment_fromstring(
                '<p><strong>Long rows.</strong> <a href="long-rows/README.md">How long must the pattern be?</a> The positive-entropy bound now uses exactly as many terms as the step. A separate proof allows a sparse set of one-site moves.</p>'))
            doc.find('h1').addnext(html.fragment_fromstring(
                '<p><strong>29 December.</strong> <a href="checkpoints/README.md">Two exact heights on an ordinary progression</a> includes the proof for every common replacement length on three letters. The <a href="https://devsingh05.github.io/math/results/progression-discrepancy/read/#statement-8">sixth edition</a> raises the general multiplier to 1.25805.</p>'))
            doc.find('h1').addnext(html.fragment_fromstring(
                '<p><strong>Advancing the start.</strong> <a href="advances/README.md">Can a large lead keep growing on one progression?</a> The five new papers include a prime-step estimate for three-letter substitutions with irrational growth.</p>'))
            doc.find('h1').addnext(html.fragment_fromstring(
                '<p><strong>30 December.</strong> <a href="persistence/README.md">How long can a lead last?</a> Three papers accompany the <a href="https://devsingh05.github.io/math/results/progression-discrepancy/read/#statement-10">seventh edition</a>, which gives 1.2580504 and a bound on consecutive advances.</p>'))
            doc.find('h1').addnext(html.fragment_fromstring(
                '<p><strong>30 December.</strong> <a href="three-letters/README.md">How far can one row climb?</a> The new proof covers all primitive three-letter substitutions. The Fourier test gives long chains on a single row at nearly every step under its hypothesis.</p>'))
            doc.find('h1').addnext(html.fragment_fromstring(
                '<p><strong>30 December.</strong> <a href="singular/README.md">Long chains with singular spectrum</a> studies approximate returns, recursive words on larger alphabets and smooth matrix products over rotations.</p>'))
            doc.find('h1').addnext(html.fragment_fromstring(
                '<p><strong>30 December.</strong> <a href="cascade/README.md">Prescribing the scores at every step</a> gives a construction for any list of targets and tests a square-root bound at three nearby steps.</p>'))
            doc.find('h1').addnext(html.fragment_fromstring(
                '<p><strong>30 December.</strong> <a href="rows/README.md">What can the spectrum tell us about one row?</a> Two colourings can agree in all lag statistics and disagree sharply at the same step.</p>'))
            doc.find('h1').addnext(html.fragment_fromstring(
                '<p><strong>30 December.</strong> <a href="clock/README.md">What stays hidden when the clock is known?</a> Many rows can score in opposite directions at one start and one length.</p>'))
        if src == 'progression-structures/rows/README.md':
            doc.find('h1').addnext(html.fragment_fromstring(
                '<p><strong>Further results.</strong> <a href="../clock/README.md">What stays hidden when the clock is known?</a> compares scores at different steps even after revealing periodic information.</p>'))
        if src == 'progression-structures/cascade/README.md':
            doc.find('h1').addnext(html.fragment_fromstring(
                '<p><strong>Further results.</strong> <a href="../rows/README.md">The entropy loss on one row</a> determines how close a row can come to maximal entropy under its internal progression constraints.</p>'))
        if src == 'progression-structures/singular/README.md':
            doc.find('h1').addnext(html.fragment_fromstring(
                '<p><strong>Further results.</strong> <a href="../cascade/README.md">Prescribing the scores at every step</a> treats any number of integer rates when no two share a positive power.</p>'))
        if src == 'progression-structures/three-letters/README.md':
            doc.find('h1').addnext(html.fragment_fromstring(
                '<p><strong>Further results.</strong> <a href="../singular/README.md">Singular spectra and chains</a> extends the substitution arguments to arbitrary alphabets under conditions on how the lengths grow.</p>'))
        if src in ('progression-structures/persistence/README.md','progression-structures/advances/README.md','progression-structures/checkpoints/README.md'):
            doc.find('h1').addnext(html.fragment_fromstring(
                '<p><strong>Further results.</strong> <a href="../three-letters/README.md">All three-letter rules and long chains</a> includes the proof for unequal lengths and the logarithmic density result.</p>'))
        if src == 'progression-structures/advances/README.md':
            doc.find('h1').addnext(html.fragment_fromstring(
                '<p><strong>Later results.</strong> <a href="../persistence/README.md">How long can a lead last?</a> explains a quantitative result under the same cap. The new general multiplier is 1.2580504.</p>'))
        if src == 'progression-structures/checkpoints/README.md':
            doc.find('h1').addnext(html.fragment_fromstring(
                '<p><strong>Further results.</strong> <a href="../advances/README.md">Advancing an intact progression</a> gives a streak of two-point gains and the result for irrational growth on three letters.</p>'))
        if src in ('progression-structures/long-rows/README.md', 'progression-structures/rigidity/README.md'):
            doc.find('h1').addnext(html.fragment_fromstring(
                '<p><strong>Later results.</strong> <a href="../checkpoints/README.md">Exact heights and equal gaps</a> gives seven further papers and links to the improved general multiplier of 1.25805.</p>'))
        if src == 'progression-structures/cubes/README.md':
            doc.find('h1').addnext(html.fragment_fromstring(
                '<p><strong>Further results.</strong> <a href="../long-rows/README.md">Growing pattern lengths</a> gives new estimates for ordinary progressions and identifies what changes if a reading can move one site.</p>'))
        if src == 'progression-structures/digits/README.md':
            doc.find('h1').addnext(html.fragment_fromstring(
                '<p><strong>Update.</strong> <a href="../cubes/README.md">The sixteenth sign</a> resolves the parity question left open below. The new result holds for every fixed dimension.</p>'))
        if src == 'progression-structures/rigidity/README.md':
            doc.find('h1').addnext(html.fragment_fromstring(
                '<p><strong>Further results.</strong> <a href="../digits/README.md">Digits and clocks</a> studies prediction from pairs of digits, the patterns on a binary cube and a new obstruction to building words by substitution.</p>'))
        if src == 'progression-structures/individual/README.md':
            doc.find('h1').addnext(html.fragment_fromstring(
                '<p><strong>Further results.</strong> <a href="../rigidity/README.md">Prime factors and prediction</a> discusses the new restrictions on a single signing and links to the improved general bound of 1.256618.</p>'))
        if src in ('progression-structures/equal-eight/README.md','progression-structures/joint/Zero.md'):
            doc.find('h1').addnext(html.fragment_fromstring(
                '<p><strong>Further results.</strong> <a href="../individual/README.md">Individual signings</a> treats every power-of-two replacement length on three letters and adds two independent tests of the square-root bound.</p>'))
        if src == 'progression-structures/adjacent/README.md':
            doc.find('h1').addnext(html.fragment_fromstring(
                '<p><strong>Update.</strong> The <a href="../joint/README.md">new two-step proof</a> removes the remaining loss in this earlier estimate. The argument below explains the limit of the previous choice of sides.</p>'))
        done.add(src)
        heading = doc.find('h1').text_content().strip()

        for link in doc.xpath('.//a[@href]'):
            href = link.get('href').strip()
            url = urlsplit(href)
            if url.scheme in ('https', 'http') and url.hostname:
                continue
            if url.scheme == 'mailto':
                continue
            if url.scheme or url.netloc or href.startswith('/') or '\\' in href:
                raise ValueError(f'Invalid link in {src}: {href}')
            if not url.path and href.startswith('#'):
                continue
            target = posixpath.normpath(posixpath.join(posixpath.dirname(src), unquote(url.path)))
            if target.startswith(('../', '/')) or target in ('.', '..'):
                raise ValueError(f'Link outside repository in {src}: {href}')
            if target in MOVED and not (source / target).exists():
                target = MOVED[target]
            path = PurePosixPath(target)
            extra = ('?' + url.query if url.query else '') + ('#' + url.fragment if url.fragment else '')
            if target.endswith('.md') and path.parts[0] == slug:
                if not re.fullmatch('[A-Za-z0-9._/-]+', target):
                    raise ValueError(f'Unsupported Markdown path in {src}: {target}')
                dest = main if target == root else main + path.relative_to(source_root).with_suffix('').as_posix().lower() + '/'
                # Keep the original verification note's supplement number.
                if target == 'progression-structures/further/README.md':
                    dest = main + 'words/'
                if target == 'progression-structures/methods/README.md':
                    dest = main + 'words/methods/'
                if target == 'progression-structures/methods/Steps.md':
                    dest = main + 'words/neighbours/'
                if target == 'progression-structures/overlap/README.md':
                    dest = main + 'words/overlap/'
                if target == 'progression-structures/equal-eight/README.md':
                    dest = main + 'words/uniform/'
                if target == 'progression-structures/adjacent/README.md':
                    dest = main + 'words/steppairs/'
                if target == 'progression-structures/joint/README.md':
                    dest = main + 'words/walk/'
                if target == 'progression-structures/joint/Zero.md':
                    dest = main + 'words/walk/zero/'
                if target == 'progression-structures/joint/Checks.md':
                    dest = main + 'words/walk/verification/'
                if target == 'progression-structures/individual/README.md':
                    dest = main + 'words/zero/'
                if target == 'progression-structures/individual/Checks.md':
                    dest = main + 'words/zero/verification/'
                if target == 'progression-structures/rigidity/README.md':
                    dest = main + 'words/zoom/'
                if target == 'progression-structures/rigidity/Checks.md':
                    dest = main + 'words/zoom/verification/'
                if target == 'progression-structures/digits/README.md':
                    dest = main + 'xor/'
                if target == 'progression-structures/digits/Checks.md':
                    dest = main + 'xor/verification/'
                if target == 'progression-structures/cubes/README.md':
                    dest = main + 'xor/whole/'
                if target == 'progression-structures/cubes/Checks.md':
                    dest = main + 'xor/whole/verification/'
                if target == 'progression-structures/long-rows/README.md':
                    dest = main + 'xor/whole/walk/'
                if target == 'progression-structures/long-rows/Checks.md':
                    dest = main + 'xor/whole/walk/verification/'
                if target == 'progression-structures/checkpoints/README.md':
                    dest = main + 'zero-entropy/'
                if target == 'progression-structures/checkpoints/Checks.md':
                    dest = main + 'zero-entropy/verification/'
                if target == 'progression-structures/advances/README.md':
                    dest = main + 'zero-entropy/window/'
                if target == 'progression-structures/advances/Checks.md':
                    dest = main + 'zero-entropy/window/verification/'
                if target == 'progression-structures/persistence/README.md':
                    dest = main + 'zero-entropy/window/persistence/'
                if target == 'progression-structures/persistence/Checks.md':
                    dest = main + 'zero-entropy/window/persistence/verification/'
                if target == 'progression-structures/three-letters/README.md':
                    dest = main + 'zero-entropy/words/'
                if target == 'progression-structures/three-letters/Checks.md':
                    dest = main + 'zero-entropy/words/verification/'
                if target == 'progression-structures/singular/README.md':
                    dest = main + 'zero-entropy/words/visits/'
                if target == 'progression-structures/singular/Checks.md':
                    dest = main + 'zero-entropy/words/visits/verification/'
                if target == 'progression-structures/cascade/README.md':
                    dest = main + 'zero-entropy/words/visits/wider/'
                if target == 'progression-structures/cascade/Checks.md':
                    dest = main + 'zero-entropy/words/visits/wider/verification/'
                if target == 'progression-structures/rows/README.md':
                    dest = main + 'zero-entropy/words/visits/wider/rows/'
                if target == 'progression-structures/rows/Checks.md':
                    dest = main + 'zero-entropy/words/visits/wider/rows/verification/'
                if target == 'progression-structures/clock/README.md':
                    dest = main + 'zero-entropy/words/with-clock/'
                if target == 'progression-structures/clock/Checks.md':
                    dest = main + 'zero-entropy/words/with-clock/verification/'
                if routes.setdefault(dest, target) != target:
                    raise ValueError(f'Route collision for {dest}')
                if target not in done:
                    pending[target] = dest
                resolved = _relative(here, dest)
            elif len(path.parts) == 1 and (source / target / 'README.md').is_file():
                resolved = _relative(here, route({'slug': target}) + 'note/')
            else:
                kind = 'tree' if url.path.endswith('/') or (source / target).is_dir() else 'blob'
                resolved = f'{REPO}/{kind}/{rev}/{quote(target)}'
            link.set('href', resolved + extra)

        _section_list(doc)
        doc.set('class', 'reading')
        article = html.tostring(doc, encoding='unicode', method='html')
        # HTML serialization encodes non-ASCII anchors. Keep the literal IDs
        # in local outline URLs so static link checkers resolve them too.
        article = re.sub(r'href="#([^"]*%[^"]*)"', lambda m: 'href="#' + escape(unquote(m[1])) + '"', article)
        original = f'{REPO}/blob/{rev}/{quote(src)}'
        nav = f'<a href="{_relative(here, route(r))}">← Result overview</a>'
        if src != root:
            nav += f' &nbsp; · &nbsp; <a href="{_relative(here, main)}">Main note</a>'
        body = (f'<div class="mast">{nav}</div>{article}'
                f'<p class="fine"><a href="{original}">Original Markdown at {rev[:7]}</a></p>')
        if src == root:
            primary = (heading, body)
        else:
            supplements.append((src, here, heading))
            children[here] = (heading, body)
    heading, body = primary
    if supplements:
        identifiers = {url: f"{r['number']:02d}.{i:02d}" for i, url in enumerate(sorted(children),1)}
        for url,(name,detail) in children.items():
            numbered = detail.replace('<article class="reading">', '<article class="reading"><div class="note-label">Supplement '+identifiers[url]+'</div>',1)
            page(url,name,r['summary_html'],numbered)
        split = '</details>' if '<details class="contents sections">' in body else '</h1>'
        body = body.replace(split, split + _supplement_list(main, supplements, identifiers), 1)
    page(main, heading, r['summary_html'], body)
    return len(done)
