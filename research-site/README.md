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
- Add the reviewed snapshot to edition-history.json as described below. Rebuild and check the links, keyboard navigation, formulas and mobile layout. Review the generated catalogue, history, paper files and sitemap before deploying.

The checks test public file integrity and navigation. They do not prove the mathematics or establish priority.

## Version history and citation

Append dated snapshots under the stable slug in `edition-history.json`. Each item has a `date` (the commit’s calendar date, YYYY-MM-DD), a `url` pinned to the full Git SHA, a `kind` and a short `detail`. Use `paper` for a PDF, `source` for a note, correction, proof or supplementary check, and `catalogue` for an update limited to the site. Keep earlier items in chronological order, including ties. A correction should name the affected statement and say what changed. Never put unreleased work here. The separate root `revisions.json` pins build inputs.

The overview updates its dates, version links and citation from these snapshots. “First recorded” is the earliest listed source date. Catalogue edits leave the cited revision unchanged. The current reference points to the stable overview. Historical links lead to specific files or trees. Earlier results and overlaps retain credit. Only set the optional `review_status` in the entry with evidence for that version. Paper statement links come from the reader.

For catalogue-only changes, append `--reuse-readers` to the build command to keep the checked-in readers byte for byte. The build checks source hashes and identical PDFs. Use the regular full build for changes to readers or paper content. Deploy `citation.js` and each `citation.bib` alongside the generated HTML and CSS.

## AI credit

The site carries one credit line, in the footer: "Curated by Astra and Dev Pratap Singh." Entries, notes and READMEs do not name a model or list which tool found or checked what. Review lines say what was checked: no independent review, a separate AI review, what Lean covers. Outside contributors are credited by name in their entry.

## Page index

rail.py adds the side index on result and note pages: the entry's pages, its supporting notes and the sections of the page. It shows in the left margin from 1280 pixels. Below that the note keeps its collapsible section list.

## Formulas on result pages

Records keep their plain-text formulas for search and for catalogue.json. typeset.json lists the pieces of each record that are formulas, written in TeX, and the abstracts of the papers taken from their LaTeX sources. The build typesets them with Pandoc and stops if the typeset text differs from the record in any symbol, letter or number. When a record's label, value, note or summary changes, update its entry in typeset.json. mathspace.py adds the thin space around named operators such as log and tr on every page.

## Index conventions

Assign each new record the next unused positive number. Never renumber a published entry when changing its position or sorting the catalogue. Main notes share the parent number. Supplement suffixes follow their sorted paths within that entry. The primary topic, optional additional subjects, outcome, method, Lean coverage and prior credit are independent fields. Use the exact assertion when setting the scope. A Lean label needs both a description of the checked statement and a link to the evidence. Keep full-paper and supporting-note counts separate.

The public catalogue supports q, view, topic, result, lean, method, sort and detail in the URL. Existing scope links are still understood. Run the checker on a clean build and verify entries in the catalogue, individual pages and CONTENTS.md together.

## Paper readers

Each publication page offers a web edition, the original PDF in a viewer, and a direct download. The other entries keep their existing notes. Pandoc renders the article as HTML and MathML. Poppler's `pdfinfo` maps sections to the published page numbers and `pdftoppm` supplies the three diagrams. Install Poppler alongside the existing build tools.

`papers.py` reads the LaTeX, including the small-tensor table rows. The website build retains the reviewed PDF files. The source manifest guards against an unintended divergence between the two formats. For a revision, build new PDFs in a fresh review folder, check the references, update the publication files and hashes together, and inspect the extracted figures. Verify the page links for the original acknowledgments as well. The W-tensor reader uses the revised publication file in `research-site/assets`.

From the math repository, with Tectonic on PATH, this command generates fresh PDF candidates and checks the HTML labels against LaTeX. Choose an unused output directory.

    python3 research-site/papers.py --tensor-repo ../tensor-geometry --compile-check /tmp/paper-review-01

Run the regular build and checker described above to generate the readers. To refresh the standalone portfolio copy from that build, export to a fresh folder and compare it with the portfolio's `papers` directory.

    python3 research-site/papers.py --tensor-repo ../tensor-geometry --portfolio /tmp/portfolio-papers-01

The reader uses Mozilla PDF.js 5.4.624 under Apache 2.0. The license is in `reader/pdfjs-LICENSE.txt`. The two local browser bundles are classic-script builds of the npm package's `build/pdf.mjs` and `build/pdf.worker.mjs`, respectively. They load only when requested. HTTP pages use a worker and load the actual PDF. A file opened from disk uses a local script containing the identical bytes and a same-thread worker, so no server is required for a preview.

## Testing the filter counts

Each tab shows how many rows would appear if you chose that collection with the other filters intact. Each dropdown uses all filters except its own. The summary compares the visible rows with the full active collection. The “Show all” link above the results removes search and filter restrictions while keeping that collection.

After a build, run `python3 research-site/check_filters.py` with Playwright for Python and Chromium installed. Set `CHROMIUM_PATH` to use a local Chromium binary. This optional check exercises every subject and collection on a narrow display.

## Square-root progression discrepancy

The erdos-177 reader builds from the released source/main.tex, the section files and main.bbl. Its original PDF, TeX files and source ZIP are pinned in paper-sources.json. Update the source commit in the record and append to edition-history.json for a revision. Use a clean full build when revising the paper. The reader checks the section and statement counts, numbered equations, internal links, bibliography and MathML against the paper.

## Publishing stronger bounds

Keep one catalogue number and one permanent overview for each mathematical question. Show the strongest verified result with its hypotheses. Record the original result and each verified improvement separately on that overview. A genuinely different question gets a related entry. A revision under stronger assumptions is not automatically a better bound.

1. Check that the domain, quantity, direction of comparison and normalization match. Verify the mathematics, credit prior work and state exactly what the formal proof covers. A numerical candidate alone does not justify changing the proved bound.
2. Commit the new paper, source, proof and verification data together. Keep the existing slug and number. Preserve the earlier source commits, PDF, preprint record and citations. Recheck the new pinned links against the source. Use the review status supported by this edition.
3. For comparable rational bounds, use the tetrahedron record’s `tracked_bound` fields as a model. Define the quantity, symbol, fixed formula, interpretation and comparison direction. Append a dated `paper` event to `edition-history.json`. Its `bound` object contains the local edition label, exact value as a string, title and proof path relative to the result folder. Include the verification path where available. Record the change in `detail`. A corrected weaker value must be identified as a correction with an explanation. Each event uses its own full, immutable PDF link. Never assign an old preprint identifier to a new edition.
4. Update the current proof links and source commit, manuscript inputs and checksums. Keep all earlier version metadata intact. Add the matching versioned Hexagon link to both the current record and its history event once public. A public source release can precede that link. Each edition gets a stable anchor, its own BibTeX and pinned artifacts. The index searches both old and current values. Updates points directly to the corresponding edition.
5. Run `python3 -B research-site/test_bounds.py` and the full build and checks above. Review the rendered edition, earlier citations, live links and search results. A site-only change uses a catalogue event and must not advance the mathematical revision date. The site builds from explicit records. It does not watch external preprint servers.
