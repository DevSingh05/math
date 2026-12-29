"""Assemble the companion notes into a bookmarked reading copy using PyMuPDF."""
from pathlib import Path
import pymupdf as pdf
import sys

root = Path(__file__).resolve().parents[1]
papers = [
    ('Rational', 'All prime dilations of a square-root word'),
    ('Spikes', 'Large steps forced by multiplicative prediction'),
    ('Swaps', 'How many bits recover a sign after prime swaps?'),
    ('PrimeRows', 'Prime rows of a single word and rules reading prime factors in order'),
    ('ManySpeeds', 'Reading one sign word at many speeds'),
    ('Local', 'Local tests using shifted multiplicative functions'),
    ('Windows', 'How long can a linear rule predict every sign?'),
    ('Concentration', 'How often can a sign window lie in a small space?'),
    ('EntropyPrice', 'The price of entropy near its maximum in progression discrepancy'),
]
dest = Path(sys.argv[1]) if len(sys.argv)>1 else root/"Rigidity.pdf"
if dest.exists():
    raise SystemExit("Choose a fresh destination path.")
out = pdf.open()
starts, toc, labels, refs = {}, [], [], []
for name, title in papers:
    path = root/(name+".pdf")
    with pdf.open(path) as doc:
        pos=len(out)
        starts[path.name]=pos
        toc.append([1,title,pos+1])
        labels.append(dict(startpage=pos, prefix=name+" ", firstpagenum=1, style="D"))
        for depth,heading,page in doc.get_toc():
            if page>0:
                toc.append([depth+1,heading,page+pos])
        for pg in doc:
            for link in pg.get_links():
                if link.get("file"):
                    refs.append((pos+pg.number,link["from"],Path(link["file"]).name))
        out.insert_pdf(doc,links=True)
out.set_toc(toc)
out.set_page_labels(labels)
for pg in out:
    for link in pg.get_links():
        if link.get("file"):
            pg.delete_link(link)
for num,rect,target in refs:
    out[num].insert_link(dict(kind=pdf.LINK_GOTO, page=starts[target], to=pdf.Point(0,0),
                              **{"from":rect}))
out.set_metadata(dict(title="Erdős 177 · What can predict the signs?",author="Dev Pratap Singh",subject="Research notes for review, 29 December 2026"))
out.save(dest,deflate=True,garbage=4)
with pdf.open(dest) as doc:
    assert len(doc)==len(out)
    for pg in doc:
        assert all(not r.get("file") for r in pg.get_links())
    for num,rect,target in refs:
        assert any(l.get("page")==starts[target] and l['from'].intersects(rect)
                   for l in doc[num].get_links())
    print(len(doc),"pages,",len(doc.get_toc()),"bookmarks,",len(refs),"companion links verified")
