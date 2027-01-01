"""Build web editions from the exact sources used by the collection."""
from collections import Counter
from pathlib import Path
from html import escape
import argparse, base64, hashlib, json, re, shutil, subprocess
from lxml import html
from mathspace import space_operators

ROOT = Path(__file__).resolve().parent
BASE = 'https://devsingh05.github.io/math/'
PRIME = 'prime-digits-151413'
BALLS = 'three-site-inequality'
AUTO = 'automatic-progressions'
STEINER = 'steiner-matching'
NIEUWLAND = 'tetrahedron-nieuwland'
INTERPOLATION = 'boolean-interpolation'
COVERING = 'reed-muller-covering'
SPECTRUM = 'reed-muller-spectrum'
REED_MULLER_PAPERS = {INTERPOLATION, COVERING, SPECTRUM}
PROGRESSION = 'progression-discrepancy'
JACOBI = 'jacobi-index'
PAIRED_SHA = 'paired-sha'
JACOBI_TOWERS = 'jacobi-towers'
SEL_PRESCRIPTION = 'selmer-prescription'
SHARP_SUPPORT = 'sharp-support'
CONDUCTORS = 'selmer-conductors'
SPIN_FAMILIES = 'spin-families'
JOINT_TWISTS = 'joint-twists'
SELMER_FOUR = 'selmer-four'
SELMER_RANKS = 'selmer-ranks'
PERMUTATION_RANKS = 'permutation-ranks'
GROWTH_25314 = 'growth-25314'
GROWTH_35142 = 'growth-35142'
MACHINES = 'extended-machines'
BASIS_CONTAINERS = 'container-bases'
RANK_THREE = 'asymptotic-rank-three'
MORDELL = 'mordell-rank-records'
HORIZON_TRACES = 'curvature-records'
WEYL_JETS = 'weyl-hierarchy'
VACUUM_RATE = 'vacuum-separation'
CROSSING_INFO = 'crossing-information'
TIDAL_INFO = 'tidal-information'
PURE_POINT = 'pure-derivatives'
ATOM_CLASS = 'atom-characterization'
PHASE_SPECTRUM = 'phase-space-spectrum'
LAW_SPECTRUM = 'late-law-spectrum'
ISOGENY = 'isogeny-criterion'
LATE_LAW = 'late-newtonian-explosions'
LIFETIMES = 'newtonian-lifetimes'
CENTRAL_VALUES = 'twisted-central-values'
BORSUK = 'borsuk-projectors'
PALINDROMES = 'palindromic-subsequences'
AMSART_PAPERS = {HORIZON_TRACES, WEYL_JETS, VACUUM_RATE, CROSSING_INFO, MORDELL, TIDAL_INFO, PURE_POINT, ATOM_CLASS, PHASE_SPECTRUM, LAW_SPECTRUM, ISOGENY, LATE_LAW, LIFETIMES, CENTRAL_VALUES, BORSUK, PALINDROMES, RANK_THREE, BASIS_CONTAINERS, MACHINES, GROWTH_35142, GROWTH_25314, PERMUTATION_RANKS, SELMER_RANKS, SELMER_FOUR, JOINT_TWISTS, CONDUCTORS, SPIN_FAMILIES, SEL_PRESCRIPTION, SHARP_SUPPORT, JACOBI, PAIRED_SHA, JACOBI_TOWERS}
LOCAL_TEX = {HORIZON_TRACES: 'Trace.tex', WEYL_JETS: 'Weyl.tex', VACUUM_RATE: 'Rate.tex', CROSSING_INFO: 'Horizon.tex', MORDELL: 'Mordell.tex', TIDAL_INFO: 'Tides.tex', PURE_POINT: 'Pure.tex', ATOM_CLASS: 'Criterion.tex', PHASE_SPECTRUM: 'Phase.tex', LAW_SPECTRUM: 'Atoms.tex', ISOGENY: 'Isogeny.tex', LATE_LAW: 'Late.tex', LIFETIMES: 'Lifetimes.tex', CENTRAL_VALUES: 'Central-Values.tex', BORSUK: 'Projectors.tex', PALINDROMES: 'Palindromes.tex', RANK_THREE: 'Rank-Three.tex', BASIS_CONTAINERS: 'Bases.tex', MACHINES: 'Machines.tex', GROWTH_35142: 'Frontier.tex', GROWTH_25314: 'Growth.tex', PERMUTATION_RANKS: 'Ranks.tex', PRIME: 'Prime-Digits.tex', AUTO: 'Automatic-Progressions.tex',
             STEINER: 'Steiner-Matching.tex', NIEUWLAND: 'main.tex',
             JOINT_TWISTS: 'Joint-Twists.tex',
             SELMER_FOUR: 'Selmer-Four.tex',
             SELMER_RANKS: 'Selmer-Ranks.tex',
             CONDUCTORS: 'Selmer-Conductors.tex', SPIN_FAMILIES: 'Spin-Families.tex',
             SEL_PRESCRIPTION: 'Selmer-Prescription.tex', SHARP_SUPPORT: 'Sharp-Support.tex',
             PAIRED_SHA: 'Paired-Sha.tex', JACOBI_TOWERS: 'Jacobi-Towers.tex',
             INTERPOLATION: 'Thresholds.tex', COVERING: 'Covering.tex', SPECTRUM: 'Spectrum.tex', JACOBI: 'Jacobi-Index.tex', PROGRESSION: 'Chords.tex'}
GEOMETRY_NOTES = {'primitive-characters': 'Characters.tex', 'circular-slices': 'Circle.tex', 'perimeter-diagram': 'Perimeter.tex', 'sharp-inner-area': 'Inner-Area.tex', 'square-boundary-partitions': 'Square-Partitions.tex', 'cheeger-nonagon': 'Nonagon.tex', 'disk-packing-deficit': 'Disk-Packing.tex'}
LOCAL_TEX.update(GEOMETRY_NOTES)
GLOBAL_NUMBERING = {BALLS, AUTO, PROGRESSION} | REED_MULLER_PAPERS | AMSART_PAPERS
SECTION_EQUATIONS = {PRIME, STEINER, NIEUWLAND}
ENDPOINT = 'erdos-177'
PAPERS = {
    MORDELL: ('102', 'The smallest Mordell curves of rank 8 and 9', '1 January 2027', 'Number theory'),
    HORIZON_TRACES: ('106', 'Prescribing infinite curvature records at a smooth Cauchy horizon', '1 January 2027', 'Analysis'),
    WEYL_JETS: ('105', 'Five sharp scales for the Weyl tensor at a smooth Cauchy horizon', '1 January 2027', 'Analysis'),
    VACUUM_RATE: ('104', 'How fast can vacuum futures separate at a smooth Cauchy horizon?', '1 January 2027', 'Analysis'),
    CROSSING_INFO: ('103', 'Tidal records at a Cauchy horizon and two notions of Gaussian recovery', '1 January 2027', 'Probability'),
    TIDAL_INFO: ('101', 'Which vacuum futures can tidal readings distinguish?', '1 January 2027', 'Probability'),
    PURE_POINT: ('100', 'When can a derivative measure be a point mass?', '1 January 2027', 'Probability'),
    ATOM_CLASS: ('99', 'K-triviality and the atoms of derivative measures', '1 January 2027', 'Probability'),
    PHASE_SPECTRUM: ('98', 'Joint local dimensions in the phase space of late Newtonian explosions', '1 January 2027', 'Probability'),
    LAW_SPECTRUM: ('97', 'Atoms and local dimensions in the limiting law of late Newtonian explosions', '1 January 2027', 'Probability'),
    ISOGENY: ('96', 'An explicit isogeny criterion for elliptic curves over the rationals', '31 December 2026', 'Number theory'),
    LATE_LAW: ('95', 'The limiting law of Newtonian launches that explode arbitrarily late', '1 January 2027', 'Probability'),
    LIFETIMES: ('94', 'Small-time bounds and algorithmic randomness for Newtonian lifetimes', '1 January 2027', 'Probability'),
    CENTRAL_VALUES: ('93', 'Prescribed valuations of twisted central values in cyclic towers of prime power degree', '31 December 2026', 'Number theory'),
    BORSUK: ('92', 'The Borsuk number of the projector set of five-dimensional space, and bounds for the projector sets of higher-dimensional spaces', '31 December 2026', 'Geometry'),
    PALINDROMES: ('91', 'Palindromic subsequences of binary words with no three equal consecutive letters: exact minima up to length 114 and the lengths at which the three-quarters bound holds', '31 December 2026', 'Combinatorics'),
    RANK_THREE: ('90', 'A chain inequality in the asymptotic spectrum of tensors, upper triangular 2×2 matrices, and the 3×3×3 tensors of asymptotic rank three', '31 December 2026', 'Tensor geometry'),
    BASIS_CONTAINERS: ('89', 'Finite bases and maximal basis width in extended permutation machines', '30 December 2026', 'Combinatorics'),
    MACHINES: ('88', 'Effective bases and enumeration for extended permutation machines', '30 December 2026', 'Combinatorics'),
    GROWTH_35142: ('87', 'A lower bound of 12.260699 for the growth rate of 35142-avoiding permutations', '30 December 2026', 'Combinatorics'),
    'primitive-characters': ('86', 'Distinguishing primitive characters on components and at primes', '30 December 2026', 'Algebra'),
    GROWTH_25314: ('85', 'A lower bound of 11.67 for the growth rate of 25314-avoiding permutations', '30 December 2026', 'Combinatorics'),
    PERMUTATION_RANKS: ('84', 'Many peaks in the ranks of permutation pattern intervals', '30 December 2026', 'Combinatorics'),
    'circular-slices': ('82', 'Sharp root counts in circular regions and two moments of an odd sample', '30 December 2026', 'Geometry'),
    'perimeter-diagram': ('75', 'The perimeter, diameter and inradius diagram for planar convex bodies', '29 December 2026', 'Geometry'),
    'sharp-inner-area': ('72', 'Inner area at fixed diameter and circumradius through every feasible depth', '28 December 2026', 'Geometry'),
    JOINT_TWISTS: ('80', 'Joint Selmer dimensions of quadratic twists', '29 December 2026', 'Number theory'),
    SELMER_FOUR: ('81', 'Four-torsion and Selmer dimensions of quadratic twists', '29 December 2026', 'Number theory'),
    SELMER_RANKS: ('83', 'Binary rank functions from simultaneous Selmer groups', '30 December 2026', 'Number theory'),
    CONDUCTORS: ('78', 'Cyclic Selmer stability ordered by conductor', '29 December 2026', 'Number theory'),
    SPIN_FAMILIES: ('79', 'One ramified prime in cyclic extensions of 2-power degree', '29 December 2026', 'Number theory'),
    SEL_PRESCRIPTION: ('76', 'Prescribing cyclic Selmer growth with trivial Galois action', '28 December 2026', 'Number theory'),
    SHARP_SUPPORT: ('77', 'Minimal ramification for prescribed Tate–Shafarevich groups', '28 December 2026', 'Number theory'),
    JACOBI_TOWERS: ('71', 'Signed Jacobi indices in prime-power cyclotomic towers', '28 December 2026', 'Number theory'),
    PAIRED_SHA: ('70', 'Prescribing the full p-primary Tate–Shafarevich group in cyclic extensions', '28 December 2026', 'Number theory'),
    'square-boundary-partitions': ('69', 'A sharp aspect ratio for square partitions with bounded boundary complexity', '28 December 2026', 'Geometry'),
    'disk-packing-deficit': ('68', 'The sum of disk radii in a square at every large packing size', '28 December 2026', 'Geometry'),
    'cheeger-nonagon': ('67', 'The constant-width nonagon is a saddle for the Cheeger constant', '28 December 2026', 'Geometry'),
    SPECTRUM: ('66', 'The first binary Reed–Muller weight congruent to two modulo four above five halves of the minimum', '28 December 2026', 'Combinatorics'),
    COVERING: ('65', 'Generalized covering radii of Reed–Muller codes at constant rate', '28 December 2026', 'Combinatorics'),
    INTERPOLATION: ('62', 'Sharp density thresholds for Boolean interpolation with arbitrary lower coefficients', '29 December 2026', 'Combinatorics'),
    PROGRESSION: ('64', 'A lower bound for arithmetic progression discrepancy at large steps', '30 December 2026', 'Combinatorics'),
    JACOBI: ('63', 'A sharp index bound for signed Jacobi sums', '28 December 2026', 'Number theory'),
    NIEUWLAND: ('61', 'The minimum Nieuwland number among tetrahedra', '28 December 2026', 'Geometry'),
    STEINER: ('60', 'A sharp matching bound for the Steiner lengths of tetrahedral faces', '25 December 2026', 'Geometry'),
    ENDPOINT: ('59', 'Sign sequences with square-root progression discrepancy: counts, local laws and a vector solution', '27 December 2026', 'Combinatorics'),
    BALLS: ('01', 'A sharp three-site inequality for Euclidean ball expansion and tensor capacities', '25 December 2026', 'Euclidean geometry'),
    'w-rate': ('02', 'The rate of conversion of W-tensors into matrix multiplication', '22 December 2026', 'Tensor geometry'),
    'small-tensor-spectrum': ('03', 'The matrix-multiplication spectrum of small tensors after ω = 9/4: matched ranks, square-zero radicals and certified conversion rates', '22 December 2026', 'Tensor geometry'),
    PRIME: ('04', 'The 15:14:13 Conjecture. Prime Last Digits in Three Neighboring Bases', '25 December 2026', 'Number theory'),
    AUTO: ('58', 'Monochromatic progressions in automatic words', '27 December 2026', 'Combinatorics'),
}
# Coordinates in the reviewed PDFs, measured on a 970px-high page. The original
# drawing commands are left to TeX, including the error bars and the axis labels.
ILLUSTRATIONS = {
    'square-boundary-partitions': [(2, 200, 85, 287, 287, 'The square split into 92 convex polygons. Each side has two corner pentagons and four intervening hexagons. The 72 interior pieces are unshaded.')],
    NIEUWLAND: [(4, 104, 77, 541, 190, 'The triangular host shadow, the trapezoidal plug shadow and the two superposed at the limiting scale. All four trapezoid vertices touch the triangle.')],
    STEINER: [(2, 178, 179, 394, 134, 'A square beside the tetrahedron obtained by raising D by height h. Thick lines mark the matching AB and CD, with the lifted endpoint on the right.'),
              (5, 229, 85, 288, 197, 'Two tangents from a vertex to the unit circle. Each has length xᵢ from the vertex to the point of contact. The angle between the radius to a contact and the ray from the center to the vertex is tᵢ.')],
    BALLS: [(2, 169, 552, 414, 183, 'Bounds for four centers. The two lines meet at the regular tetrahedron.'),
            (8, 155, 543, 432, 137, 'Opposite long edges of a tetrahedron and the altitude of a face.')],
    PRIME: [(28, 106, 486, 543, 199, 'Estimates and sampling intervals for each weight at 20 through 100 digits.')]
}
THEOREMS = dict(theorem='Theorem', proposition='Proposition', lemma='Lemma', corollary='Corollary',
                remark='Remark', definition='Definition', prop='Proposition', cor='Corollary',
                conj='Conjecture', hyp='Hypothesis')
LABEL = r'\\label\{([^}]+)\}'
BRACED = r'\{((?:[^{}]|\{(?:[^{}]|\{[^{}]*\})*\})*)\}'


def run(cmd, data=None, cwd=None):
    r = subprocess.run(cmd, input=data, capture_output=True, text=True, cwd=cwd)
    if r.returncode or r.stderr.strip():
        raise RuntimeError(f'{cmd[0]}: {r.stderr[:3600]}')
    return r.stdout


def pandoc(source):
    # Check Pandoc's intermediate form so a new unsupported environment
    # never silently disappears as raw TeX during the HTML export.
    doc = run(['pandoc', '-f', 'latex+raw_tex', '-t', 'json', '--fail-if-warnings'], source)
    def audit(node):
        if isinstance(node, dict):
            if node.get('t') in ('RawInline', 'RawBlock', 'Cite'):
                raise ValueError('Unhandled LaTeX: ' + str(node)[:380])
            audit(node.get('c'))
        if isinstance(node, list):
            for child in node:
                audit(child)
    audit(json.loads(doc)['blocks'])
    result = run(['pandoc','-f','json','-t','html5','--mathml','--wrap=none','--fail-if-warnings'], doc)
    return space_operators(result)


def anchors(pdf):
    return {key: int(page) for page, key in re.findall(r'^\s*(\d+)\s+\[.+?\]\s+"([^"]+)"',
            run(['pdfinfo','-dests',str(pdf)]), re.M)}


class Edition:
    def __init__(self, slug, source, pdf, folder):
        self.slug, self.source, self.pdf, self.folder = slug, source, pdf, folder
        self.labels, self.markers, self.count = {}, {}, Counter()
        self.pages = anchors(pdf)
        self.total = int(re.search(r'Pages:\s*(\d+)', run(['pdfinfo',str(pdf)]))[1])
        self.contents = []
        self.head = ''
        self.appendix = False

    def block(self, markup):
        key = f'READERBLOCK{len(self.markers)}X'
        self.markers[key] = markup
        return '\n\n' + key + '\n\n'

    def tag(self, key, number, default):
        if not key:
            return default
        if key in self.labels:
            raise ValueError('Duplicate label ' + key)
        self.labels[key] = (str(number),default)
        return default

    def heading(self, ident, name, number='', level=2, page=None):
        self.contents.append((ident, name, str(number), level, page))
        label = f'<span class="secno">{number}</span> ' if number else ''
        return self.block(f'<h{level} id="{ident}" data-page="{page or 1}">{label}{escape(name)}</h{level}>')

    def structural(self,m):
        if m[0] == r'\appendix':
            self.appendix = True
            self.count['section'] = 0
            return ''
        if m['kind']:
            kind, title = m['kind'], m['name']
            if '\\' in title or '$' in title:
                raise ValueError(f'Typeset this new heading: {title}')
            if kind.endswith('*'):
                self.count['star'] += 1
                page = self.pages['section*.' + str(self.count['star'])]
                return self.heading(title.lower().replace(' ', '-'), title,
                                    level=3 if kind=='subsection*' else 2, page=page)
            if kind=='subsection':
                self.count[kind] += 1
                number = self.head+'.'+str(self.count[kind])
                level, pdf_key = 3, 'subsection.'+number
            else:
                self.count['section'] += 1
                self.head = chr(64+self.count['section']) if self.appendix else str(self.count['section'])
                number = self.head
                self.count['subsection'] = 0
                if self.slug not in GLOBAL_NUMBERING:
                    self.count['theorem'] = 0
                if self.slug in SECTION_EQUATIONS:
                    self.count['equation'] = 0
                level, pdf_key = 2, ('appendix.' if self.appendix else 'section.')+number
            ident = self.tag(m['hkey'],number,'sec-'+number.replace('.','-'))
            return self.heading(ident, title, number, level, self.pages[pdf_key])
        if m['thm']:
            self.count['theorem'] += 1
            number = ('' if self.slug in GLOBAL_NUMBERING else self.head+'.')+str(self.count['theorem'])
            ident = self.tag(m['tkey'],number,'statement-'+number.replace('.','-'))
            title = THEOREMS[m['thm']]+' '+number
            if m['thmtitle']:
                title += ' ('+m['thmtitle']+')'
            return self.block(f'<section class="statement" id="{ident}">')+r'\textbf{'+title+r'.} '
        if m['endthm']:
            if self.slug in (PAIRED_SHA, JACOBI_TOWERS, SEL_PRESCRIPTION, SHARP_SUPPORT, CONDUCTORS, SPIN_FAMILIES, JOINT_TWISTS, SELMER_FOUR, SELMER_RANKS):
                page = self.pages[f'theorem.{self.count["theorem"]}']
                return self.block(f'<p class="ack"><a href="@@PDF@@" data-pdf-page="{page}">Original PDF, page {page}</a></p></section>')
            return self.block('</section>')
        if m['equation']:
            env, eq = m['equation'],m['content']
            parts = [eq] if env=='equation' else re.split(r'\\\\(?=\s*\n)',eq)
            numbers = []
            for line in parts:
                if r'\notag' in line:
                    numbers.append('<span></span>')
                    continue
                self.count['equation'] += 1
                number = (self.head+'.' if self.slug in SECTION_EQUATIONS else '')+str(self.count['equation'])
                keys = re.findall(LABEL,line)
                assert len(keys)==1, line
                ident = self.tag(keys[0],number,'eq-'+number.replace('.','-'))
                numbers.append(f'<a id="{ident}" href="#{ident}">({number})</a>')
            eq = re.sub(LABEL,'',eq).replace(r'\notag','')
            value = r'\['+eq+r'\]' if env=='equation' else r'\begin{align*}'+eq+r'\end{align*}'
            return (self.block('<div class="numbered">')+value+
                    self.block('<div class="numbers">'+''.join(numbers)+'</div></div>'))
        raise ValueError(m[0])

    def picture(self,m):
        n = self.count['picture']
        page, x, y, w, h, alt = ILLUSTRATIONS[self.slug][n]
        self.count['picture'] += 1
        file = 'figure-'+str(n+1)
        if self.slug == NIEUWLAND:
            # The diagram comes from the checked TeX input, so moving it to
            # another page does not change the image in the reader.
            figure = self.source.with_name('shadows.pdf')
            run(['pdftoppm','-singlefile','-png','-scale-to','2160',str(figure),str(self.folder/file)])
            with (self.folder/(file+'.png')).open('rb') as image:
                header = image.read(24)
            width = int.from_bytes(header[16:20], 'big')
            height = int.from_bytes(header[20:24], 'big')
            assert width and height and header[12:16] == b'IHDR'
            return self.block(f'<a class="diagram" href="{file}.png"><img loading="lazy" src="{file}.png" width="{width}" height="{height}" alt="{escape(alt)}"></a>')
        run(['pdftoppm','-singlefile','-png','-scale-to','3880','-f',str(page),'-l',str(page),
             '-x',str(x*4),'-y',str(y*4),'-W',str(w*4),'-H',str(h*4),str(self.pdf),str(self.folder/file)])
        return self.block(f'<a class="diagram" href="{file}.png"><img loading="lazy" src="{file}.png" width="{w*4}" height="{h*4}" alt="{escape(alt)}"></a>')

    def caption(self,m):
        kind = 'figure' if m[2].startswith('fig:') else 'table'
        self.count[kind] += 1
        number = self.count[kind]
        ident = self.tag(m[2],number,f'{kind}-{number}')
        return self.block(f'<div class="caption" id="{ident}">')+r'\textbf{'+kind.title()+' '+str(number)+'.} '+m[1]+self.block('</div>')

    def reference(self,m):
        number, anchor = self.labels[m[2]]
        label = '('+number+')' if m[1]=='eqref' else number
        return r'\hyperlink{'+anchor+'}{'+label+'}'

    def cite(self,m):
        numbers = [self.bib[k.strip()] for k in m[2].split(',')]
        refs = ', '.join(r'\hyperlink{bib-'+str(n)+'}{'+str(n)+'}' for n in numbers)
        return '['+refs+(', '+m[1] if m[1] else '')+']'

    def rank_display(self, m):
        # The rank and path arguments use explicit tags outside the ordinary counter.
        tag = re.search(r'\\tag\{(R\d+|45\.[123]|47\.[1-6]|\*)\}\s*$', m[1])
        if not tag:
            return m[0]
        number = tag[1]
        anchor = 'half-rank' if number == '*' else number.replace('.', '-')
        link = f'<a id="eq-{anchor}" href="#eq-{anchor}">({number})</a>'
        return (self.block('<div class="numbered">') + r'\[' + m[1][:tag.start()] + r'\]' +
                self.block('<div class="numbers">'+link+'</div></div>'))

    def convert(self):
        tex = self.source.read_text()
        first_interpolation = self.slug == INTERPOLATION and self.source.name == 'Interpolation.tex'
        macros = '\n'.join(line for line in tex.splitlines() if line.startswith(r'\newcommand')
                           and not line.startswith((r'\newcommand{\sect}',r'\newcommand{\lead}',r'\newcommand{\whisker}')))
        preamble, tex = tex.split(r'\begin{abstract}',1)
        tex, refs = re.split(r'\\begin\{thebibliography\}\{[A-Za-z0-9]+\}',tex)
        refs = refs.split(r'\end{thebibliography}')[0]
        # Keep explicit citation labels in both the text and the bibliography.
        labels = re.findall(r'\\bibitem\[([A-Za-z0-9]+)\]',refs)
        refs = re.split(r'\\bibitem(?:\[[A-Za-z0-9]+\])?\{([^}]+)\}',refs)[1:]
        keys = refs[::2]
        self.bib = dict(zip(keys, labels or range(1, len(keys)+1), strict=True))
        if self.slug == AUTO:
            # amsart layout commands have no counterpart in the web edition.
            tex = tex.replace(r'\maketitle\enlargethispage{1\baselineskip}', '')
            tex = re.sub(r'\\lbl'+BRACED, lambda m:r'\textbf{'+m[1]+'.} ', tex)
            tex = tex.replace(r'\par}', '}')
        elif self.slug in GEOMETRY_NOTES:
            # The print proof ends flush right. Keep the square in the reader.
            tex = tex.replace(r'\hfill$\square$', r'$\square$')
            msc = re.search(r'\\subjclass\[2020\]'+BRACED,preamble)[1]
            keywords = re.search(r'\\keywords'+BRACED,preamble)[1]
            tex = tex.replace(r'\maketitle',r'\emph{2020 Mathematics Subject Classification.} '
                              + msc + '.\n\n' + r'\emph{Key words and phrases.} '+ keywords + '.')
            tex = re.sub(r'\\begin\{tikzpicture\}.*?\\end\{tikzpicture\}',self.picture,tex,flags=re.S)
        elif self.slug in AMSART_PAPERS:
            if self.slug == GROWTH_25314:
                # Page-space directives apply only to the print edition.
                tex = re.sub(r'\\Needspace\{\d+\\baselineskip\}', '', tex)
            keywords = re.search(r'\\keywords'+BRACED,preamble)[1]
            msc = re.search(r'\\subjclass\[2020\]'+BRACED,preamble)[1]
            tex = tex.replace(r'\maketitle', r'\emph{2020 Mathematics Subject Classification.} '
                              + msc + '.\n\n' + r'\emph{Key words and phrases.} ' + keywords + '.')
            # A subscript ends a TeX command, as in \ord_\ell(p).
            for name, op in re.findall(r'\\DeclareMathOperator\{\\([A-Za-z]+)\}\{([A-Za-z]+)\}', preamble):
                tex = re.sub(r'\\'+name+r'(?![A-Za-z])', r'\\operatorname{'+op+'}', tex)
            if self.slug == SHARP_SUPPORT:
                tex = tex.replace(r'\bigm|', r'\mid').replace(r'\biggm|', r'\mid')
            if self.slug == CONDUCTORS:
                tex = tex.replace(r'\qed', '□').replace(r'\hspace{36mm}', r'\qquad')
            if self.slug in (PAIRED_SHA, SHARP_SUPPORT, SPIN_FAMILIES, JOINT_TWISTS, SELMER_FOUR, SELMER_RANKS):
                tex = tex.replace(r'\smallskip', '').replace(r'\texorpdfstring{$T$}{T}', 'T')
        elif self.slug == PROGRESSION:
            tex = tex.replace(r'\maketitle', '')
        elif first_interpolation:
            keywords = re.search(r'\\keywords'+BRACED,preamble)[1]
            tex = tex.replace(r'\maketitle', r'\emph{Key words and phrases.} '+keywords+'.')
            tex = tex.replace(r'\smallskip', '')
            tex = re.sub(r'\\supp\b', r'\\operatorname{supp}', tex)
            tex = tex.replace('exponent in [E]', r'exponent in \cite{E}')
            # Keep the empty set distinct from the diameter sign in MathML.
            tex = tex.replace(r'\varnothing', r'\emptyset')
            tex = re.sub(r'\\\\\s*\\bottomrule', '', tex)
        elif self.slug in REED_MULLER_PAPERS:
            tex = re.sub(r'\\(?:maketitle|smallskip|hfill)\b', '', tex)
            tex = re.sub(r'\\(supp|wt)\b', r'\\operatorname{\1}', tex)
            tex = re.sub(r'\}\s*\n\\label\{(sec:[^}]+)\}', r'}\\label{\1}', tex)
            if self.slug == INTERPOLATION:
                # The subsection title refers to the first numbered theorem.
                tex = tex.replace(r'\subsection{Consequences of Theorem~\ref{pair}}',
                                  r'\subsection{Consequences of Theorem 1}')
                tex = re.sub(r'\\\[(.*?)\\\]', self.rank_display, tex, flags=re.S)
                tex = re.sub(r'\((R\d+)\)', r'\\hyperlink{eq-\1}{(\1)}', tex)
                if self.source.parent.name in {'v24', 'v25', 'v26', 'v27', 'v28', 'v29', 'v30', 'v31', 'v32', 'v33', 'v34', 'v35', 'v36', 'v37', 'v38', 'v39', 'v40', 'v41', 'v42', 'v43', 'v44', 'v45', 'v46', 'v47', 'v48', 'v49', 'v50', 'v51', 'v52', 'v53', 'v54', 'v55', 'v56', 'v57', 'v58', 'v59', 'v60', 'v61', 'v62'}:
                    tex = re.sub(r'\(45\.([123])\)', r'\\hyperlink{eq-45-\1}{(45.\1)}', tex)
                if self.source.parent.name in {'v25', 'v26', 'v27', 'v28', 'v29', 'v30', 'v31', 'v32', 'v33', 'v34', 'v35', 'v36', 'v37', 'v38', 'v39', 'v40', 'v41', 'v42', 'v43', 'v44', 'v45', 'v46', 'v47', 'v48', 'v49', 'v50', 'v51', 'v52', 'v53', 'v54', 'v55', 'v56', 'v57', 'v58', 'v59', 'v60', 'v61', 'v62'}:
                    tex = re.sub(r'\(47\.([1-6])\)', r'\\hyperlink{eq-47-\1}{(47.\1)}', tex)
        elif self.slug == NIEUWLAND:
            tex = tex.replace(r'\maketitle', '').replace(r'\smallskip', '')
            tex = re.sub(r'\\includegraphics\[[^]]+\]\{shadows\.pdf\}', self.picture, tex)
            tex = re.sub(r'\}\s*\\label\{fig:regular\}', lambda m:r'}\label{fig:regular}', tex)
            tex = tex.replace('@{}','')
            refs = [re.sub(r'\\doi\{([^}]+)\}', lambda m:r'\url{https://doi.org/'+m[1]+'}', part) for part in refs]
        elif self.slug == STEINER:
            tex = tex.replace(r'\maketitle', '')
            tex = re.sub(r'\\begin\{tikzpicture\}.*?\\end\{tikzpicture\}',self.picture,tex,flags=re.S)
            tex = re.sub(r'\\(conv|per)\b', r'\\operatorname{\1}', tex)
        # The existing tensor papers link to the disclosures in their PDFs.
        elif self.slug!=PRIME:
            page = {'w-rate':10,'small-tensor-spectrum':21,BALLS:11}[self.slug]
            tex, done = re.subn(r'\\(?:lead|paragraph)\{Acknowledg[^}]+\}.*?(?=\n\s*\n)',
                lambda m:self.block(f'<p class="ack"><a href="@@PDF@@" data-pdf-page="{page}">Acknowledgments · original PDF, page {page}</a></p>'),
                tex, flags=re.S)
            assert done==1
        if self.slug == AUTO or first_interpolation:
            # Pandoc accepts booktabs rules in tabular but not in math arrays.
            tex = re.sub(r'\\begin\{array\}.*?\\end\{array\}',
                         lambda m:re.sub(r'\\(?:top|mid|bottom)rule', '', m[0]), tex, flags=re.S)
        tex = re.sub(r'\{\\small\\raggedright\s*$|\\begingroup\s*\\small\s*$','',tex)
        tex = self.heading('abstract','Abstract',page=1) + tex.replace(r'\end{abstract}', '\n\n')
        # Preserve inter-column spacing in non-math table rows.
        tex = re.sub(r'\\quad(?=\d+\.\d+\()', '\u2003',tex)
        tex = re.sub(r'\\rowinput\{(compute/[a-z-]+\.tex)\}', lambda m:(self.source.parent/m[1]).read_text(),tex)
        tex = re.sub(r'\\begin\{picture\}.*?\\end\{picture\}',self.picture,tex,flags=re.S)
        tex = re.sub(r'\\caption'+BRACED+LABEL,self.caption,tex,flags=re.S)
        tex = re.sub(r'\\begin\{(?:table|figure|center)\}(?:\[[^]]+\])?|\\end\{(?:table|figure|center|minipage)\}|\\begin\{minipage\}\{[^}]+\}', '\n\n',tex)
        tex = re.sub(r'\\setlength\{[^}]+\}\{[^}]+\}|\\(?:centering|small|footnotesize|clearpage|newpage|medskip|noindent)\b','',tex)
        tex = re.sub(r'\\cmidrule\(lr\)\{[^}]*\}','',tex)
        tex = re.sub(r'\\(lead|paragraph)'+BRACED, lambda m:'\n\n'+r'\textbf{'+m[2]+('.' if m[1]=='lead' else '')+'} ',tex)
        thms = '|'.join(THEOREMS)
        headings = r'(?:section|subsection)\*?' if self.slug in AMSART_PAPERS or self.slug in GEOMETRY_NOTES else 'section|sect|subsection'
        tex = re.sub(
            r'\\appendix|\\(?P<kind>'+headings+r')\{(?P<name>[^{}]+)\}(?:\\label\{(?P<hkey>[^}]+)\})?|'
            r'\\begin\{(?P<thm>'+thms+r')\}(?:\[(?P<thmtitle>.*)\])?(?:\\label\{(?P<tkey>[^}]+)\})?|'
            r'\\end\{(?P<endthm>'+thms+r')\}|'
            r'\\begin\{(?P<equation>equation|align)\}(?P<content>[\s\S]*?)\\end\{(?P=equation)\}', self.structural,tex)
        if self.slug==PRIME:
            tex = tex.replace(r'\section*{AI assistance}',self.heading('assistance','AI assistance',page=31))
        elif self.slug == STEINER:
            tex = tex.replace(r'\section*{Acknowledgment}',
                              self.heading('acknowledgment','Acknowledgment',page=self.pages['section*.1']))
        elif self.slug == NIEUWLAND:
            tex = tex.replace(r'\subsection*{AI acknowledgement}',
                              self.heading('acknowledgement','AI acknowledgement',page=self.pages['section*.1']))
        elif first_interpolation:
            for i, title in enumerate(('Reproducibility', 'Acknowledgment'), 1):
                tex = tex.replace(r'\section*{'+title+'}',
                                  self.heading(title.lower(),title,page=self.pages[f'section*.{i}']))
        elif self.slug in REED_MULLER_PAPERS:
            # Paragraphs and tagged displays also advance hyperref's anonymous counter.
            # The final destinations belong to the closing sections and the bibliography.
            titles = re.findall(r'\\section\*\{([^}]+)\}', tex)
            last = max(int(k.split('.')[1]) for k in self.pages if k.startswith('section*.'))
            for i, title in enumerate(titles, last-len(titles)):
                tex = tex.replace(r'\section*{'+title+'}',
                                  self.heading(title.lower().replace(' ', '-'),title,page=self.pages[f'section*.{i}']))
        assert r'\label{' not in tex
        tex += self.heading('references','References',page=self.pages.get('cite.'+refs[0],self.total))
        if labels:
            tex += self.block('<div class="references" role="list">')
            for label, entry in zip(labels,refs[1::2],strict=True):
                tex += self.block(f'<div id="bib-{label}" role="listitem">')
                tex += r'\textbf{['+label+']} '+entry.strip()+self.block('</div>')
            tex += self.block('</div>')
        else:
            tex += self.block('<ol class="references">')
            for n, entry in enumerate(refs[1::2],1):
                tex += self.block(f'<li id="bib-{n}">')+entry.strip()+self.block('</li>')
            tex += self.block('</ol>')
        tex = re.sub(r'\\(ref|eqref)\{([^}]+)\}',self.reference,tex)
        tex = re.sub(r'\\cite(?:\[([^\]]*)\])?\{([^}]+)\}',self.cite,tex)
        tex = re.sub(r'\{\\rm\s+([^{}]+)\}',r'{\\mathrm{\1}}',tex)
        if self.slug == INTERPOLATION and self.source.parent.name in ('v13', 'v14', 'v15', 'v16', 'v17', 'v18', 'v19', 'v20', 'v21', 'v22', 'v23', 'v24', 'v25', 'v26', 'v27', 'v28', 'v29', 'v30', 'v31', 'v32', 'v33', 'v34', 'v35', 'v36', 'v37', 'v38', 'v39', 'v40', 'v41', 'v42', 'v43', 'v44', 'v45', 'v46', 'v47', 'v48', 'v49', 'v50', 'v51', 'v52', 'v53', 'v54', 'v55', 'v56', 'v57', 'v58', 'v59', 'v60', 'v61', 'v62'):
            # The extra TeX column spacing has no MathML equivalent here.
            tex = tex.replace(r'{c|rr@{\qquad}c|rr}', '{c|rrc|rr}')
        if self.slug == INTERPOLATION and self.source.parent.name in ('v43', 'v44', 'v45', 'v46', 'v47', 'v48', 'v49', 'v50', 'v51', 'v52', 'v53', 'v54', 'v55', 'v56', 'v57', 'v58', 'v59', 'v60', 'v61', 'v62'):
            tex = tex.replace(r'\hspace{24mm}', r'\qquad')
        if self.slug == INTERPOLATION and self.source.parent.name in ('v46', 'v47', 'v48', 'v49', 'v50', 'v51', 'v52', 'v53', 'v54', 'v55', 'v56', 'v57', 'v58', 'v59', 'v60', 'v61', 'v62'):
            # Separate the second case from the row break for the inline math count.
            tex = tex.replace(r'\\(.95,3.78)', r'\\ (.95,3.78)')
        result = pandoc(macros+'\n\n'+tex)
        for key, value in self.markers.items():
            tag = '<p>'+key+'</p>'
            assert result.count(tag)==1, (key,value,result[result.find(key)-130:result.find(key)+155])
            result = result.replace(tag,value)
        doc = html.fragment_fromstring(result,create_parent='article')
        ids = doc.xpath('//*[@id]/@id')
        assert len(ids)==len(set(ids))
        for url in doc.xpath('.//a[starts-with(@href,"#")]/@href'):
            assert url.startswith('#pdf-') or url[1:] in ids, url
        assert self.count['picture'] == len(ILLUSTRATIONS.get(self.slug,[]))
        assert len(doc.xpath('.//table')) == tex.count(r'\begin{tabular}')
        assert len(doc.xpath('.//div[@class="proof"]')) == tex.count(r'\begin{proof}')
        if first_interpolation or self.slug in AMSART_PAPERS or self.slug == PROGRESSION:
            counts = (self.total, len(self.contents), len(doc.xpath('.//section[@class="statement"]')),
                      len(doc.xpath('.//div[@class="numbers"]/a')), len(self.labels), len(self.bib))
            expected = {HORIZON_TRACES: (12, 19, 7, 28, 43, 8),
                        WEYL_JETS: (12, 22, 7, 31, 46, 5),
                        VACUUM_RATE: (12, 22, 9, 22, 40, 5),
                        CROSSING_INFO: (9, 14, 7, 18, 31, 4),
                        MORDELL: (9, 16, 11, 0, 22, 16),
                        TIDAL_INFO: (9, 14, 7, 16, 29, 7),
                        PURE_POINT: (9, 12, 8, 16, 31, 10),
                        ATOM_CLASS: (8, 12, 9, 14, 30, 10),
                        PHASE_SPECTRUM: (9, 17, 6, 14, 27, 12),
                        LAW_SPECTRUM: (10, 20, 9, 14, 30, 10),
                        ISOGENY: (20, 27, 19, 23, 57, 39),
                        LATE_LAW: (7, 13, 4, 7, 16, 6),
                        LIFETIMES: (10, 11, 12, 11, 29, 10),
                        CENTRAL_VALUES: (15, 26, 12, 7, 26, 31),
                        BORSUK: (12, 21, 15, 2, 26, 28),
                        PALINDROMES: (10, 17, 10, 3, 17, 3),
                        RANK_THREE: (16, 20, 21, 11, 37, 24),
                        BASIS_CONTAINERS: (9, 12, 7, 3, 10, 15),
                        MACHINES: (8, 11, 12, 3, 15, 14),
                        GROWTH_35142: (4, 9, 5, 4, 9, 4),
                        GROWTH_25314: (7, 11, 10, 5, 16, 6),
                        PERMUTATION_RANKS: (5, 9, 6, 1, 7, 6),
                        INTERPOLATION: (11, 18, 7, 8, 24, 21), JACOBI: (7, 13, 6, 4, 10, 11),
                        JOINT_TWISTS: (11, 19, 10, 16, 25, 11),
                        SELMER_FOUR: (18, 30, 12, 8, 20, 18),
                        SELMER_RANKS: (8, 13, 8, 13, 21, 12),
                        CONDUCTORS: (11, 24, 5, 12, 17, 18), SPIN_FAMILIES: (9, 11, 8, 16, 24, 4),
                        SEL_PRESCRIPTION: (10, 18, 5, 19, 24, 10), SHARP_SUPPORT: (10, 14, 7, 17, 24, 10),
                        PAIRED_SHA: (8, 14, 5, 13, 18, 15), JACOBI_TOWERS: (7, 11, 7, 2, 9, 8),
                        PROGRESSION: {
                            'v2': (11, 16, 4, 5, 11, 9),
                            'v3': (17, 25, 5, 5, 13, 9),
                            'v4': (18, 29, 6, 5, 14, 9),
                            'v5': (20, 33, 7, 5, 15, 9),
                            'v6': (22, 37, 8, 5, 16, 9),
                            'v7': (28, 45, 10, 9, 22, 10),
                        }.get(self.source.parent.name, (8, 9, 3, 4, 8, 9))}
            assert counts == expected[self.slug], (self.slug, counts)
            if self.slug in AMSART_PAPERS:
                assert doc.xpath('.//h2/@id | .//h3/@id') == [item[0] for item in self.contents]
                statements = range(1, counts[2]+1)
                equations = range(1, counts[3]+1)
                assert doc.xpath('.//section[@class="statement"]/@id') == [f'statement-{i}' for i in statements]
                assert doc.xpath('.//div[@class="numbers"]/a/@id') == [f'eq-{i}' for i in equations]
                if self.slug in (PAIRED_SHA, JACOBI_TOWERS, SEL_PRESCRIPTION, SHARP_SUPPORT, CONDUCTORS, SPIN_FAMILIES, JOINT_TWISTS, SELMER_FOUR, SELMER_RANKS):
                    links = doc.xpath('.//section[@class="statement"]//a/@data-pdf-page')
                    assert links == [str(self.pages[f'theorem.{i}']) for i in statements]
                    assert all(f'equation.{i}' in self.pages for i in equations)
        elif self.slug in REED_MULLER_PAPERS:
            assert len(self.contents) == 2 + len(titles) + sum(k.startswith(('section.', 'subsection.')) for k in self.pages)
            assert len(doc.xpath('.//section[@class="statement"]')) == sum(k.startswith('theorem.') for k in self.pages)
            assert len(doc.xpath('.//li')) == tex.count(r'\item')
            equations = sum(k.startswith('equation.') for k in self.pages)
            tagged = sum(k.startswith('AMS.') for k in self.pages)
            numbers = doc.xpath('.//div[@class="numbers"]/a/@id')
            ordinary = [f'eq-{i}' for i in range(1, equations+1)]
            ranks = [f'eq-R{i}' for i in range(1, tagged+1)]
            if self.slug == INTERPOLATION and self.source.parent.name in ('v3', 'v4', 'v5', 'v6', 'v7', 'v8', 'v9', 'v10', 'v11', 'v12', 'v13', 'v14', 'v15', 'v16', 'v17', 'v18', 'v19', 'v20', 'v21', 'v22', 'v23', 'v24', 'v25', 'v26', 'v27', 'v28', 'v29', 'v30', 'v31', 'v32', 'v33', 'v34', 'v35', 'v36', 'v37', 'v38', 'v39', 'v40', 'v41', 'v42', 'v43', 'v44', 'v45', 'v46', 'v47', 'v48', 'v49', 'v50', 'v51', 'v52', 'v53', 'v54', 'v55', 'v56', 'v57', 'v58', 'v59', 'v60', 'v61', 'v62'):
                # Section 7 resumes the ordinary numbering after (R1) to (R8).
                path_tags = [f'eq-45-{i}' for i in range(1, 4)] if self.source.parent.name in {'v24', 'v25', 'v26', 'v27', 'v28', 'v29', 'v30', 'v31', 'v32', 'v33', 'v34', 'v35', 'v36', 'v37', 'v38', 'v39', 'v40', 'v41', 'v42', 'v43', 'v44', 'v45', 'v46', 'v47', 'v48', 'v49', 'v50', 'v51', 'v52', 'v53', 'v54', 'v55', 'v56', 'v57', 'v58', 'v59', 'v60', 'v61', 'v62'} else []
                if self.source.parent.name in {'v25', 'v26', 'v27', 'v28', 'v29', 'v30', 'v31', 'v32', 'v33', 'v34', 'v35', 'v36', 'v37', 'v38', 'v39', 'v40', 'v41', 'v42', 'v43', 'v44', 'v45', 'v46', 'v47', 'v48', 'v49', 'v50', 'v51', 'v52', 'v53', 'v54', 'v55', 'v56', 'v57', 'v58', 'v59', 'v60', 'v61', 'v62'}:
                    path_tags.extend(f'eq-47-{i}' for i in range(1, 7))
                extra = 2 if self.source.parent.name in {'v27', 'v28', 'v29', 'v30', 'v31', 'v32', 'v33', 'v34', 'v35', 'v36', 'v37', 'v38', 'v39', 'v40', 'v41', 'v42', 'v43', 'v44', 'v45', 'v46', 'v47', 'v48', 'v49', 'v50', 'v51', 'v52', 'v53', 'v54', 'v55', 'v56', 'v57', 'v58', 'v59', 'v60', 'v61', 'v62'} else 0
                if int(self.source.parent.name[1:]) >= 35:
                    extra += 5  # The rank profile and the two-dimensional normal comparison.
                if int(self.source.parent.name[1:]) >= 41:
                    extra += 1  # The two tails in the distance comparison.
                if int(self.source.parent.name[1:]) >= 58:
                    extra += 3  # The affine orbit, the rank test and the overlap bound.
                if int(self.source.parent.name[1:]) >= 59:
                    extra += 2  # Greedy loss and the conditional variance bound.
                ordinary_tail = ordinary[10:]
                split_tags = []
                if int(self.source.parent.name[1:]) >= 61:
                    extra += 1  # Tangent in the first-hit comparison.
                    split_tags = ['eq-half-rank']
                    ordinary_tail = ordinary[10:23] + split_tags + ordinary[23:]
                if int(self.source.parent.name[1:]) >= 62:
                    extra += 4  # The depth test, stopped path, monotone kernel and dual.
                assert (equations, tagged) == (10 + extra, 8 + len(path_tags) + len(split_tags)), (equations, tagged)
                assert numbers == ordinary[:6] + ranks[:8] + ordinary[6:10] + path_tags + ordinary_tail, numbers
            else:
                assert numbers == ordinary + ranks
        if self.slug in REED_MULLER_PAPERS or self.slug in AMSART_PAPERS or self.slug == PROGRESSION:
            assert set(self.bib) == {k[5:] for k in self.pages if k.startswith('cite.')}
            assert len(doc.xpath('.//math[@display="inline"]')) == tex.count('$') // 2 + tex.count(r'\(')
            assert len(doc.xpath('.//math[@display="block"]')) == tex.count(r'\[') + tex.count(r'\begin{align*}')
            assert not doc.xpath('.//merror | .//a//a')
        if self.slug in GEOMETRY_NOTES:
            assert len(doc.xpath('.//section[@class="statement"]')) == sum(k.startswith('theorem.') for k in self.pages)
            assert set(self.bib) == {k[5:] for k in self.pages if k.startswith('cite.')}
            assert not doc.xpath('.//merror | .//a//a')
        return result


def assets(site):
    from art import mark
    dest = site/'reader'
    shutil.copytree(ROOT/'reader', dest, dirs_exist_ok=True)
    (dest/'mark.svg').write_text(mark().replace('<svg ', '<svg xmlns="http://www.w3.org/2000/svg" '))


def paper_source(slug, math, tensors):
    lock = json.loads((ROOT/'tensor-lock.json').read_text())
    if slug == ENDPOINT:
        revision = json.loads((ROOT/'records'/f'{slug}.json').read_text())['source_commit']
        return math/slug/'source'/'main.tex', f'https://github.com/DevSingh05/math/tree/{revision}/{slug}/source'
    if slug in LOCAL_TEX:
        record = json.loads((ROOT/'records'/f'{slug}.json').read_text())
        src = math/slug/record.get('source_subdir','')/LOCAL_TEX[slug]
        revision = record.get('source_commit','main')
        if slug in (PAIRED_SHA, JACOBI_TOWERS, SEL_PRESCRIPTION, SHARP_SUPPORT, CONDUCTORS, SPIN_FAMILIES, JOINT_TWISTS, SELMER_FOUR, SELMER_RANKS):
            assert re.fullmatch('[0-9a-f]{40}', revision), slug
            assert str(record['number']) == PAPERS[slug][0], slug
        source_url = f'https://github.com/DevSingh05/math/blob/{revision}/{src.relative_to(math).as_posix()}'
    else:
        entry = next(t for t in lock['papers'] if t['slug']==slug)
        rel = Path(entry['path']).parent/'main.tex'
        src = tensors/rel
        source_url = f'https://github.com/DevSingh05/tensor-geometry/blob/{lock["revision"]}/{rel}'
    return src,source_url


def check_sources(math, tensors):
    manifest=json.loads((ROOT/'paper-sources.json').read_text())
    for name, digest in manifest.items():
        f=(math if Path(name).parts[0]==ENDPOINT or Path(name).parts[0] in LOCAL_TEX else tensors/'papers')/name
        if hashlib.sha256(f.read_bytes()).hexdigest()!=digest:
            raise ValueError(f'Review the paper revision, figures and PDF before updating the source manifest: {name}')


def edition(slug, source, pdf, folder):
    if slug == ENDPOINT:
        from endpoint_reader import EndpointEdition
        return EndpointEdition(slug, source, pdf, folder)
    return Edition(slug, source, pdf, folder)


def make_page(slug, math, tensors, site, portfolio=False):
    from art import mark
    source, source_url=paper_source(slug,math,tensors)
    parent=site/('' if portfolio else 'results')/slug
    folder=parent if portfolio else parent/'read'
    folder.mkdir(exist_ok=True, parents=True)
    pdf, = parent.glob('*.pdf')
    reader=edition(slug,source,pdf,folder)
    body=reader.convert()
    body=re.sub('(<math [^>]*display="block"[^>]*>.*?</math>)',r'<span class="formula">\1</span>',body,flags=re.S)
    assert body.count('class="formula"') == body.count('display="block"')
    body=body.replace('<table>', '<div class="table-wrap" tabindex="0"><table>').replace('</table>','</table></div>')
    nav=[]
    for ident, title, number, level, page in reader.contents:
        if number: number=f'<span>{number}</span>'
        nav.append(f'<a class="{"indent" if level==3 else "section"}" href="#{ident}">{number}{escape(title)}</a>')
    number,title,date,topic=PAPERS[slug]
    heading=escape(title)
    if slug==PRIME:
        heading=heading.replace('. Prime Last','<small>Prime Last')+'</small>'
    if slug == ENDPOINT:
        heading=heading.replace(': counts', '<small>Counts')+'</small>'
    if slug=='small-tensor-spectrum':
        heading=heading.replace(': matched','<small>Matched')+'</small>'
    url=BASE+'results/'+slug+'/'
    back='../../index.html#'+('conjectures' if slug==PRIME else 'research')+'/'+slug if portfolio else '../index.html'
    local='' if portfolio else '../'
    fields=dict(TITLE=escape(title),HEADING=heading,TOPIC=topic,DATE=date,NO=number,
        PUBLISHED='2026/12/'+date[:2],SLUG=slug,MARK=mark(),PAGES=str(reader.total),
        CANONICAL=url+'read/',PDFURL=url+pdf.name,ASSETS='../reader/' if portfolio else '../../../reader/',
        BACK=back, BACKLABEL='Portfolio' if portfolio else 'Overview',
        BIB=local+'citation.bib', FILE=pdf.name,OVERVIEW=url if portfolio else '../index.html',
        SOURCE=source_url,NAV='\n        '.join(nav),BODY=body.replace('@@PDF@@',local+pdf.name), PDF=local+pdf.name)
    if slug == STEINER or slug in AMSART_PAPERS:
        # Publication can postdate the manuscript.
        first = json.loads((ROOT/'edition-history.json').read_text())[slug][0]
        fields['PUBLISHED'] = first['date'].replace('-', '/')
    if slug in LOCAL_TEX:
        record = json.loads((ROOT/'records'/f'{slug}.json').read_text())
        if record.get('tracked_bound'):
            from datetime import date as calendar_date
            versions = [v for v in json.loads((ROOT/'edition-history.json').read_text())[slug] if v.get('bound')]
            fields['PUBLISHED'] = versions[0]['date'].replace('-', '/')
            day = calendar_date.fromisoformat(versions[-1]['date'])
            fields['DATE'] = day.strftime('%d %B %Y').lstrip('0')
            if len(versions)>1:
                fields['DATE'] += ' · '+versions[-1]['bound']['edition']
    if slug == BASIS_CONTAINERS and source.parent.name.startswith('v'):
        fields['DATE'] += ' · ' + source.parent.name
    result=re.sub('@@([A-Z]+)@@',lambda m:fields[m[1]],(ROOT/'paper-template.html').read_text())
    assert '@@' not in result
    (folder/'index.html').write_text(re.sub(r'(?m)^[ \t]+$', '', result))
    # This copy is requested only for file: URLs. Hosted readers fetch the PDF directly.
    data=base64.b64encode(pdf.read_bytes()).decode('ascii')
    (folder/'local-pdf.js').write_text('window.paperBytes="'+data+'";\n')
    return reader


def export_portfolio(math,tensors,site,output):
    check_sources(math,tensors)
    output.mkdir(exist_ok=True,parents=True)
    assets(output)
    for slug in PAPERS:
        src=site/'results'/slug
        dest=output/slug
        dest.mkdir(exist_ok=True)
        pdf, = src.glob('*.pdf')
        for f in [pdf,src/'citation.bib']:
            shutil.copyfile(f,dest/f.name)
        make_page(slug,math,tensors,output,True)


def compile_check(math,tensors,output,compiler):
    """Rebuild PDFs in a fresh directory. Never replace a released file during a build."""
    output.mkdir(parents=True,exist_ok=False)
    for slug in PAPERS:
        src,_=paper_source(slug,math,tensors)
        dest=output/slug
        dest.mkdir()
        if slug == ENDPOINT:
            shutil.copytree(src.parent, dest, dirs_exist_ok=True)
        else:
            shutil.copyfile(src,dest/src.name)
            if slug == NIEUWLAND:
                shutil.copyfile(src.parent/'shadows.pdf',dest/'shadows.pdf')
        for f in (src.parent/'compute').glob('*-rows.tex'):
            (dest/'compute').mkdir(exist_ok=True)
            shutil.copyfile(f,dest/'compute'/f.name)
        subprocess.run([compiler,'--untrusted','--keep-intermediates',src.name],cwd=dest,check=True)
        aux=(dest/src.with_suffix('.aux').name).read_text()
        labels=dict(re.findall(r'\\newlabel\{([^}]+)\}\{\{([^}]+)\}',aux))
        bib=dict(re.findall(r'\\bibcite\{([^}]+)\}\{([^}]+)\}',aux))
        if slug == ENDPOINT:
            labels={k:v for k,v in labels.items() if not k.endswith('@cref') and not k.startswith('tocindent')}
        reader=edition(slug,src,dest/src.with_suffix('.pdf').name,dest)
        reader.convert()
        # amsart adds internal tocindent labels when measuring the contents.
        assert {k:v for k,v in labels.items() if not re.fullmatch(r'tocindent-?\d+', k)}=={k:v[0] for k,v in reader.labels.items()},slug
        assert bib=={k:str(v) for k,v in reader.bib.items()},slug
        print(slug,reader.total,'pages,',len(labels),'labels and',len(bib),'references checked')


if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--math-repo',type=Path,default=ROOT.parent)
    ap.add_argument('--tensor-repo',type=Path,required=True)
    ap.add_argument('--site',type=Path,default=ROOT/'site')
    ap.add_argument('--compile-check',type=Path)
    ap.add_argument('--tectonic',default='tectonic')
    ap.add_argument('--portfolio',type=Path)
    args=ap.parse_args()
    if args.compile_check:
        compile_check(args.math_repo,args.tensor_repo,args.compile_check,args.tectonic)
    if args.portfolio:
        export_portfolio(args.math_repo,args.tensor_repo,args.site,args.portfolio)
