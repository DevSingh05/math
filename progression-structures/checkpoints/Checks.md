# Checking the seven papers on exact heights and large steps

[Overview](README.md) · [Complete PDF](https://devsingh05.github.io/math/progression-structures/checkpoints/Checkpoints.pdf) · [Download the files](https://devsingh05.github.io/math/progression-structures/checkpoints/Checkpoints.zip) · [Checksums](SHA256SUMS)

The collection includes seven Lean files and 66 selected statements. These are partial verifications. The complete proofs have no external peer review.

## What was checked

- [Clocks](lean/Clocks.lean) has eight checks, including the second moment for two conditional draws, separation of slopes, telescoping and exact repayment. The characteristic factor argument, multiple recurrence and passage to the original signing are written proofs.
- [Mixed](lean/Mixed.lean) has eleven checks for the finite frequency argument, including the sparse expansion and the final repetition contradiction. The Fourier estimates and reductions from earlier substitution results are written proofs.
- [Intact](lean/Intact.lean) has four checks, including the full finite binary edge bound by induction and the estimate for the gap sum. The spectral estimates and choices of offsets are written proofs.
- [ShortGaps](lean/ShortGaps.lean) has nine checks for the entropy, selection and height estimates. The passage between scales and the spectral projection are written proofs.
- [Returns](lean/Returns.lean) has thirteen checks, including the branching count, projection estimate and comparison of exponents. The inverse theorem and measure arguments are separate inputs.
- [Lacunary](lean/Lacunary.lean) has seven checks for orientation, extraction of starts, cost of changes and the two choices for a move. The almost sure statements and Fourier estimates are written proofs.
- [TreePrice](lean/TreePrice.lean) has fourteen checks concerning the finite digit construction, projections, rounding and the numerical ceiling. The simultaneous approximation and passage to a limit remain written arguments.

## Reproduction

From the extracted directory, verify the files with the command below.

~~~sh
shasum -a 256 -c SHA256SUMS
~~~

From a built Mathlib project using Lean 4.33.1 and Mathlib revision 0df444a360eaa60ab8c11dca51a86af692955474, run the checking script.

~~~sh
lake env sh /absolute/path/to/checkpoints/checks/recheck.sh
~~~

The script compiles with warnings treated as errors in a fresh directory. The [audit](checks/audit.py) checks each named declaration against its axiom report. The reports in the download are in the logs directory.

The individual papers use pdfLaTeX. Compile each source three times. With PyMuPDF installed, run the following from the collection directory with a fresh output path to combine the seven PDFs and check the internal links.

~~~sh
python3 checks/collect.py /path/to/new-copy.pdf
~~~
