"""Give named operators such as log, min and tr the thin space TeX sets around them.

Pandoc writes \\log k as an upright name followed by an invisible function-application sign.
Browsers set no space there, so "6 log k" prints as "6logk". This adds the space and nothing else.
"""
import re
from lxml import etree

NS = '{http://www.w3.org/1998/Math/MathML}'
SCRIPTS = {NS + t for t in ('msup', 'msub', 'msubsup', 'munder', 'mover', 'munderover')}
MATH = re.compile(r'<math\b.*?</math>', re.S)


def _named(el):
    return (el.tag == NS + 'mrow' and len(el) == 2 and el[0].tag == NS + 'mi' and el[0].get('mathvariant') == 'normal'
            and len(el[0].text or '') > 1 and el[1].tag == NS + 'mo' and el[1].text == '\u2061')


def _fence(el):
    while el is not None and el.tag == NS + 'mrow' and len(el):
        el = el[0]
    return el is not None and el.tag == NS + 'mo'


def _thin():
    space = etree.Element(NS + 'mspace')
    space.set('width', '0.167em')
    return space


def _fix(match):
    source = match.group(0)
    if '\u2061' not in source and '&#8289;' not in source:
        return source
    root = etree.fromstring(source)
    changed = False
    for op in [el for el in root.iter(NS + 'mrow') if _named(el)]:
        unit = op
        while unit.getparent() is not None and unit.getparent().tag in SCRIPTS and unit.getparent()[0] is unit:
            unit = unit.getparent()
        after, before = unit.getnext(), unit.getprevious()
        if after is not None and after.tag != NS + 'mspace' and not _fence(after):
            unit.addnext(_thin()); changed = True
        if before is not None and before.tag not in (NS + 'mspace', NS + 'mo') and not (before.tag == NS + 'mi' and before.text == '/'):
            unit.addprevious(_thin()); changed = True
    return etree.tostring(root, encoding='unicode') if changed else source


def space_operators(page):
    return MATH.sub(_fix, page)
