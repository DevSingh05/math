"""Render public research notes from immutable, independently checkable snapshots."""
from hashlib import sha1
from html import escape, unescape
import json
from pathlib import Path
import re
import subprocess
from notes import HIGHLIGHT_OFF
from urllib.parse import quote, urlsplit

ROOT = Path(__file__).resolve().parent / 'external-notes'
EXTERNAL = json.loads((ROOT / 'manifest.json').read_text(encoding='utf-8'))

# The original notes use Unicode and plaintext formulas, with Lean and Python
# fragments in code blocks. Only typeset explicitly identified prose expressions.
FORMULAS = {
    'oeis-a189409': {
        'a(n) = (p₁p₂⋯pₙ)² + 1': r'a(n) = (p_1 p_2 \cdots p_n)^2 + 1',
    },
    'oeis-a234309': {
        '2^φ(k) + 2^φ(n−k) − 1': r'2^{\varphi(k)} + 2^{\varphi(n-k)} - 1',
        '2^φ(k) + 2^φ(43295−k) − 1': r'2^{\varphi(k)} + 2^{\varphi(43295-k)} - 1',
        '2^x + 2^y': r'2^x + 2^y',
        'b^(N+1) ≡ b² (mod N)': r'b^{N+1} \equiv b^2 \pmod{N}',
        'b^(2^x) · b^(2^y)': r'b^{2^x}\cdot b^{2^y}',
        '2^13441 − 1': r'2^{13441} - 1',
    },
    'oeis-a234360': {
        '(k+1)^φ(n−k) + k': r'(k+1)^{\varphi(n-k)} + k',
        '(k+1)^(φ(n−k)/2) − k': r'(k+1)^{\varphi(n-k)/2} - k',
        'k(k+1)^φ(n−k) + 1': r'k(k+1)^{\varphi(n-k)} + 1',
        'k(k+1)^(φ(n−k)/2) − 1': r'k(k+1)^{\varphi(n-k)/2} - 1',
        'N − 1 = k(k+1)^φ': r'N-1 = k(k+1)^\varphi',
    },
    'oeis-a234388': {
        '2^k (2^φ(m) − 1) + 1': r'2^k(2^{\varphi(m)}-1)+1',
        '2^k (2^φ(m) − 1) − 1': r'2^k(2^{\varphi(m)}-1)-1',
        '2^k (2^φ(n−k) − 1) − 1': r'2^k(2^{\varphi(n-k)}-1)-1',
        '2^k·h with h < 2^k': r'2^k\cdot h$ with $h < 2^k',
    },
    'oeis-a346149': {
        'n^k + n + 1': r'n^k + n + 1',
        'n^r + n + 1': r'n^r + n + 1',
    },
    'oeis-a349787': {
        'n = x² + y^k + 2^a + 2^b': r'n = x^2 + y^k + 2^a + 2^b',
        '2^a ≤ n': r'2^a \le n',
        'm = n − 2^a − 2^b': r'm = n - 2^a - 2^b',
    },
}

def _markdown(slug, entry):
    content = (ROOT / (slug + '.md')).read_bytes()
    oid = sha1(b'blob %d\0' % len(content) + content).hexdigest()
    if oid != entry['blob']:
        raise ValueError(f'Wrong Git blob for {slug} at {entry["commit"]}')
    md = content.decode('utf-8')
    for old, formula in FORMULAS.get(slug, {}).items():
        if old not in md:
            raise ValueError(f'Review the formulas in {slug} after updating the source')
        md = md.replace(old, '$' + formula + '$')
    if slug == 'oeis-a215174':
        md = (r"""# Unique sums of two prime squares

[OEIS A215174](https://oeis.org/A215174) asks for the least positive integer
$m$ with exactly $n$ distinct prime factors and exactly one representation
$m=p^2+q^2$ with primes $p\le q$. The results below report a search for
$n=10,11,12$. The divisibility conjecture for all $n\ge3$ remains open.

## What was checked

For each reported candidate, the listed prime pair gives the right sum.
A separate calculation enumerated every unordered sum of two integer
squares for these three candidates. There were 256, 512 and 1,024
representations respectively, each time with exactly one prime pair.

In fact, these integers are all twice a product of $n-1$ distinct primes
congruent to 1 modulo 4. Each such prime splits into two conjugate Gaussian
primes. Choosing one from each pair and multiplying by $1+i$ gives all
representations up to multiplication by a unit. Taking absolute values and
ignoring order identifies conjugate choices, leaving $2^{n-2}$ pairs.

Minimality also requires excluding smaller integers. The author reports a
complete search, including local runs below $4.6\times10^{19}$ for $n=12$.
Those exclusions have not been independently reproduced here.

## Reported search results

""" + md.removeprefix('# Results\n\n'))
    return md

def render_external(r, page, route):
    """Render one external summary's linked research note."""
    slug = r['slug']
    entry = EXTERNAL[slug]
    revision = entry['commit']
    repo = entry['repo']
    if not (re.fullmatch('[a-f0-9]{40}', revision) and
            re.fullmatch(r'DevSingh05/(?:oeis-a\d{6}|calc)', repo)):
        raise ValueError(f'Bad snapshot metadata for {slug}')
    base = f'https://github.com/{repo}'
    original = f'{base}/blob/{revision}/{entry["path"]}'
    rendered = subprocess.run(
        ['pandoc', '-f', 'gfm+tex_math_dollars-raw_html', '-t', 'html5',
         '--mathml', '--fail-if-warnings', HIGHLIGHT_OFF],
        text=True, input=_markdown(slug, entry), capture_output=True,
    )
    if rendered.returncode:
        raise ValueError(f"Pandoc failed for {slug}: {rendered.stderr}")

    def rewrite(match):
        target = unescape(match.group(1))
        url = urlsplit(target)
        if url.scheme == 'https' and url.hostname:
            return match.group()
        if not re.fullmatch(r'[\w./-]+', target) or '..' in target or target.startswith('/'):
            raise ValueError(f'Unexpected relative link in {slug}: {target}')
        kind = 'tree' if target in ('data',) or target.endswith('/Generated') else 'blob'
        return 'href="' + escape(f'{base}/{kind}/{revision}/{quote(target)}') + '"'

    html = re.sub(r'href="([^"]*)"', rewrite, rendered.stdout)
    if '<math' not in html or '<script' in html or '<img' in html:
        raise ValueError('Unexpected rendered HTML in ' + slug)
    label = 'Source data' if slug == 'oeis-a215174' else 'Original research note'
    body = (
        '<div class="mast"><a href="../index.html">← Result overview</a></div>'
        f'<article class="reading">{html}</article>'
        f'<p class="fine"><a href="{escape(original)}">{label} at {revision[:9]}</a></p>'
    )
    page(route(r) + 'note/', r['title'] + ' · Research note', r['summary_html'], body)
