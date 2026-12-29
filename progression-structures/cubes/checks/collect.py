"""Assemble the companion notes into a bookmarked reading copy using PyMuPDF."""
from pathlib import Path
import pymupdf as pdf
import sys

root = Path(__file__).resolve().parents[1]
papers = [
    ('Towers', 'All fixed Gowers norms on the digits of a square-root word'),
    ('Ordinary', 'Ordinary progressions seen through a digit rule'),
    ('Rate', 'The best agreement at a fixed prediction rate'),
    ('Distal', 'What a tower of compact groups can learn from the signs'),
    ('Matches', 'What can predict whether two signs agree?'),
    ('Axes', 'Fixed digit directions and prediction on nearby intervals'),
    ('Branch', 'How much parity must remain unpredictable?'),
    ('Countermodel', 'What digit uniformity and sparse prediction allow'),
    ('Labels', 'When can a signing reuse unknown signs?'),
    ('Copies', 'Prediction after removing every repeated sign'),
]
dest = Path(sys.argv[1]) if len(sys.argv)>1 else root/"Corners.pdf"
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
out.set_metadata(dict(title="Erdős 177 · The sixteenth sign and ordinary progressions",author="Dev Pratap Singh",subject="Research notes for review, 29 December 2026"))
out.save(dest,deflate=True,garbage=4)
with pdf.open(dest) as doc:
    assert len(doc)==len(out)
    for pg in doc:
        assert all(not r.get("file") for r in pg.get_links())
    for num,rect,target in refs:
        assert any(l.get("page")==starts[target] and l['from'].intersects(rect)
                   for l in doc[num].get_links())
    print(len(doc),"pages,",len(doc.get_toc()),"bookmarks,",len(refs),"companion links verified")
