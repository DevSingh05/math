"""Web edition of the progression discrepancy paper, from its released TeX and BBL.

Use the common paper reader's HTML, text converter and PDF destinations.
Resolve the shared statement counters and cleveref labels in source order.
Fail on unsupported markup rather than omit it from the web edition.
"""
import re
from lxml import html
from papers import Edition, LABEL, pandoc

STRUCTURE = re.compile(
    r'^\\(?P<head>part|(?:sub){0,2}section)(?P<star>\*?)\{(?P<title>.*)\}\s*$'
    r'|\\begin\{(?P<kind>theorem[A-D]?|lemma|proposition|corollary|conjecture|hypothesis|definition|remark)\}'
    r'(?:\[(?P<description>[^\n]*)\])?(?:\\label\{(?P<key>[^}]+)\})?'
    r'|\\end\{(?P<end>theorem[A-D]?|lemma|proposition|corollary|conjecture|hypothesis|definition|remark)\}'
    r'|\\begin\{(?P<equation>equation|align)\}(?P<content>[\s\S]*?)\\end\{(?P=equation)\}',
    re.M)
LIST = re.compile(r'\\begin\{(enumerate|itemize)\}(?:\[([^\]]*)\])?([\s\S]*?)\\end\{\1\}')


class EndpointEdition(Edition):
    def section(self, m):
        kind, title = m['head'], m['title']
        # Headings can include braces or a TeX/PDF alternative, but each is one line.
        title, _, key = title.partition(r'}\label{')
        if kind == 'part' or m['star']:
            self.count['star'] += 1
            ident = 'part-' + str(self.count['star'])
            page = self.pages['section*.' + str(self.count['star'] + 1)]
            return self.heading(ident, title, level=2 if kind == 'part' else 3, page=page)
        self.count[kind] += 1
        if kind == 'section':
            self.count['theorem'] = self.count['equation'] = self.count['subsection'] = 0
            self.head = str(self.count['section'])
        if kind != 'subsubsection':
            self.count['subsubsection'] = 0
        number = '.'.join(str(self.count[k]) for k in
                          ('section', 'subsection', 'subsubsection') if self.count[k])
        ident = self.tag(key, number, 'sec-' + number.replace('.', '-'))
        if key:
            self.names[key] = 'Section'
        page = self.pages[kind + '.' + number]
        if 'Proof of ' in title:
            target = re.search(r'\\cref\*?\{([^}]+)\}', title)[1]
            title = 'Proof of ' + self.names[target] + ' ' + self.labels[target][0]
        if '$' in title:
            # Text labels for navigation. The heading itself retains the original mathematics.
            plain = {'8': 'Sieved arcs and the bound exp(−a(log log N)²)',
                     '11.4': 'Small complexity, R₀ ≤ R ≤ N⁽¹⁄²⁰⁾',
                     '11.5': 'Large complexity, R > N⁽¹⁄²⁰⁾'}[number]
            level = 2 if kind == 'section' else 3
            self.contents.append((ident, plain, number, level, page))
            title = re.sub(r'\\texorpdfstring\{(\$.*?\$)\}.*',r'\1',title)
            # Pandoc converts a math heading in context. Replace only the paragraph delimiters.
            self.math_heads[ident] = (level, number, page)
            return '\n\nMATHHEAD' + ident.replace('-', 'X') + 'Y ' + title + '\n\n'
        assert '\\' not in title, title
        return self.heading(ident, title, number, 2 if kind == 'section' else 3, page)

    def structural(self, m):
        if m['head']:
            return self.section(m)
        if m['end']:
            return self.block('</section>')
        if m['equation']:
            numbers = []
            for key in re.findall(LABEL, m['content']):
                self.count['equation'] += 1
                number = self.head + '.' + str(self.count['equation'])
                assert 'equation.' + number in self.pages
                ident = self.tag(key, number, 'eq-' + number.replace('.', '-'))
                self.names[key] = 'Equation'
                numbers.append(f'<a id="{ident}" href="#{ident}">({number})</a>')
            eq = re.sub(LABEL, '', m['content'])
            value = r'\['+eq+r'\]' if m['equation']=='equation' else r'\begin{align*}'+eq+r'\end{align*}'
            return (self.block('<div class="numbered">') + value +
                    self.block('<div class="numbers">'+''.join(numbers)+'</div></div>'))
        kind, key, description = m['kind'], m['key'], m['description']
        if kind[-1].isupper():
            number, kind = kind[-1], 'theorem'
        else:
            self.count['theorem'] += 1
            number = self.head + '.' + str(self.count['theorem'])
            assert 'theorem.' + number in self.pages, number
        ident = self.tag(key, number, 'statement-' + number.replace('.', '-'))
        if key:
            self.names[key] = kind.title()
        if description:
            # Keep the index title separate from the links to supporting statements.
            name, sep, rest = description.partition(r', \cref')
            label = ' (' + name + ')'
            more = r' (\cref' + rest + ')' if sep else ''
        else:
            label = more = ''
        return (self.block(f'<section class="statement" id="{ident}">') +
                r'\textbf{' + kind.title() + ' ' + number + label + '.}' + more + ' ')

    def crossref(self, key):
        num, anchor = self.labels[key]
        return r'\hyperlink{' + anchor + '}{' + self.names[key] + '~' + num + '}'

    def list_block(self, m):
        kind, fmt, items = m.groups()
        if kind == 'itemize':
            opening, closing = '<ul>', '</ul>'
        else:
            typ = next(t for key,t in [('roman','i'),('alph','a'),('arabic','1')] if key in fmt)
            opening, closing = f'<ol type="{typ}">', '</ol>'
        before, *parts = re.split(r'\\item\b', items)
        assert not before.strip() and parts
        return (self.block(opening) +
                ''.join(self.block('<li>')+s.strip()+self.block('</li>') for s in parts) +
                self.block(closing))

    def convert(self):
        self.names, self.math_heads = {}, {}
        root = self.source.parent
        main = self.source.read_text()
        preamble = (root/'preamble.tex').read_text()
        macros = '\n'.join(line.split('%')[0] for line in preamble.splitlines()
                           if line.startswith(r'\newcommand') and 'statementspace' not in line)
        macros += r"""
\newcommand{\E}{\mathbb{E}}
\newcommand{\Var}{\operatorname{Var}}
\newcommand{\norm}[1]{\lVert #1\rVert}
"""
        tex = self.heading('abstract','Abstract',page=1)
        tex += main.split(r'\begin{abstract}')[1].split(r'\end{abstract}')[0]
        tex += main.split(r'\clearpage')[1]
        tex = re.sub(r'\\input\{([^}]+)\}', lambda m:(root/(m[1]+'.tex')).read_text(), tex)
        tex = re.sub(r'(?m)^%.*$|^\\providecommand.*$|^\\Needspace.*$', '', tex)
        tex = re.sub(r'\\(?:begingroup|small|par|endgroup|noindent|qedhere)\b','',tex)
        tex = tex.replace(r'\qed', '□')
        tex = tex.replace(r'\sideset{}{^*}\sum',r'\sum^{*}')
        tex = re.sub(r'\\[bB]ig[lr]\b', '', tex)
        tex = STRUCTURE.sub(self.structural, tex)
        assert r'\label{' not in tex
        tex = LIST.sub(self.list_block, tex)
        tex = re.sub(r'\\begin\{proof\}(?:\[([^\]]+)\])?',
                     lambda m:self.block('<div class="proof">')+r'\emph{'+(m[1] or 'Proof')+'.} ',tex)
        tex = re.sub(r'\\end\{proof\}', lambda m:' □'+self.block('</div>'), tex)
        refs = re.split(r'\\bibitem\{([^}]+)\}', (root/'main.bbl').read_text().split(r'\end{thebibliography}')[0])[1:]
        self.bib = {key:i for i,key in enumerate(refs[::2],1)}
        tex += self.heading('references','References',page=self.pages['cite.'+refs[0]])
        tex += self.block('<ol class="references">')
        for n, entry in enumerate(refs[1::2],1):
            entry = entry.strip().replace(r'\bysame','——')
            tex += self.block(f'<li id="bib-{n}">')+entry+self.block('</li>')
        tex += self.block('</ol>')
        tex = re.sub(r'\\[cC]refrange\{([^}]+)\}\{([^}]+)\}',
                     lambda m:self.crossref(m[1])+' through '+self.crossref(m[2]),tex)
        tex = re.sub(r'\\[cC]ref\{([^}]+)\}',
                     lambda m:' and '.join(self.crossref(k) for k in m[1].split(',')),tex)
        tex = re.sub(r'\\(ref|eqref)\{([^}]+)\}',self.reference,tex)
        tex = re.sub(r'\\cite(?:\[([^\]]*)\])?\{([^}]+)\}',self.cite,tex)
        tex = re.sub(r'\{\\rm\s+([^{}]+)\}',r'{\\mathrm{\1}}',tex)
        result = pandoc(macros+'\n\n'+tex)
        result = re.sub(r'<p>(READERBLOCK[0-9]+X)</p>', lambda m:self.markers.pop(m[1]), result)
        assert not self.markers, list(self.markers.items())[:3]
        for ident,(level, number, page) in self.math_heads.items():
            key = 'MATHHEAD' + ident.replace('-', 'X') + 'Y '
            result, n = re.subn('<p>'+key+'(.*?)</p>',
                lambda m:f'<h{level} id="{ident}" data-page="{page}"><span class="secno">{number}</span> {m[1]}</h{level}>',
                result,flags=re.S)
            assert n == 1, ident
        doc=html.fragment_fromstring(result,create_parent='article')
        ids = doc.xpath('//*[@id]/@id')
        assert len(ids)==len(set(ids))
        for url in doc.xpath('.//a[starts-with(@href,"#")]/@href'):
            assert url[1:] in ids, url
        assert len(doc.xpath('.//section[@class="statement"]')) == 100
        assert len(doc.xpath('.//div[@class="proof"]')) == 70
        assert len(doc.xpath('.//div[@class="numbers"]/a')) == 64
        assert len(self.bib) == 43 and len(self.labels) == 191
        assert len(self.contents) == 96
        assert len(doc.xpath('.//math[@display="inline"]')) == tex.count('$') // 2
        assert len(doc.xpath('.//math[@display="block"]')) == tex.count(r'\[') + tex.count(r'\begin{align*}')
        assert not doc.xpath('.//merror | .//a//a')
        return result
