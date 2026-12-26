# Building the research site

The source for each local result remains in its existing question folder. Each record in this directory controls one overview, with stable links to the proofs, papers, credit and related research. The site is pre-rendered so GitHub Pages can continue serving main at the root with .nojekyll.

## Rebuild locally

Install Python 3.12, lxml and Pandoc 3.x. Check out DevSingh05/tensor-geometry alongside this math repository at the source revision in tensor-lock.json. From the math repository root, run

    python3 research-site/build.py --math-repo . --revision "$(git rev-parse HEAD)" --tensor-repo ../tensor-geometry
    python3 research-site/check.py

The reference build used Pandoc 3.1.11.1. Newer Pandoc versions can serialize the same formulas differently. On Pandoc 3.8, the renderer retries rejected numeric equation tags as parenthesized numbers. All other conversion warnings remain fatal.

The output is research-site/site/. Run builds with no stale output directory. Verify every change and copy the generated files only to the root. Keep all original source directories in place. Do not commit the temporary output folder.

## Adding work

- For a local note, add its source folder and a matching JSON record. Use a stable slug, a plain-language teaser, the precise conclusion, assumptions, priority, verification evidence and related links. The renderer follows linked Markdown supplements. Update incoming related links for new records.
- The other repositories are represented by exact snapshots in external-notes/ with commit and Git blob IDs. Update both when refreshing a note.
- For a new tensor release, review the LaTeX, PDF, computations and verification scope. Update the revision, file list and SHA-256 checksums in tensor-lock.json, along with the corresponding record and the release text. The W-rate paper at the original source revision has a stale binary. Its local replacement is verified against the revised LaTeX and embedded as assets/w-rate-revised.pdf. Keep the original release tag intact.
- Announce revisions in each record's history. Rebuild and check the links, keyboard navigation, formulas and mobile layout. Review the generated catalogue, history, paper files and sitemap before deploying.

The checks test public file integrity and navigation. They do not prove the mathematics or establish priority.

## AI credit

The site carries one credit line, in the footer: "Curated by Astra and Dev Pratap Singh." Entries, notes and READMEs do not name a model or list which tool found or checked what. Review lines say what was checked: no independent review, a separate AI review, what Lean covers. Outside contributors are credited by name in their entry.

## Page index

rail.py adds the side index on result and note pages: the entry's pages, its supporting notes and the sections of the page. It shows in the left margin from 1280 pixels. Below that the note keeps its collapsible section list.

## Formulas on result pages

Records keep their plain-text formulas for search and for catalogue.json. typeset.json lists the pieces of each record that are formulas, written in TeX, and the abstracts of the papers taken from their LaTeX sources. The build typesets them with Pandoc and stops if the typeset text differs from the record in any symbol, letter or number. When a record's label, value, note or summary changes, update its entry in typeset.json. mathspace.py adds the thin space around named operators such as log and tr on every page.

## Index conventions

Assign each new record the next unused positive number. Never renumber a published entry when changing its position or sorting the catalogue. Main notes share the parent number. Supplement suffixes follow their sorted paths within that entry. The primary topic, optional additional subjects, outcome, method, Lean coverage and prior credit are independent fields. Use the exact assertion when setting the scope. A Lean label needs both a description of the checked statement and a link to the evidence. Keep full-paper and supporting-note counts separate.

The public catalogue supports q, view, topic, result, lean, method, sort and detail in the URL. Existing scope links are still understood. Run the checker on a clean build and verify entries in the catalogue, individual pages and CONTENTS.md together.
