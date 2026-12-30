# Checking the three papers on persistence

[Overview](README.md) · [Combined PDF](https://devsingh05.github.io/math/progression-structures/persistence/Persistence.pdf) · [Source archive](https://devsingh05.github.io/math/progression-structures/persistence/Persistence.zip) · [Checksums](SHA256SUMS)

The three files include 26 selected statements checked in Lean. The analytic arguments and the full proofs remain outside the formal checks.

- [Spans](lean/Spans.lean) checks five steps concerning rounding to signs, hitting the low points of the walk, score changes and the cost of a product. The logarithmic integral estimate and asymptotic construction are written arguments.
- [Hinge](lean/Hinge.lean) checks twelve statements including the exact change in route, gain calculations for successive cycles and the two opposite scores. The limiting averages and selection of steps are written arguments.
- [Pairs](lean/Pairs.lean) checks nine statements on frequency cells, large and small contributions and the information bound. The spectral argument, the inverse theorem for convolution and the quantitative choice of scales remain written proofs.

From the extracted folder check the files using the command below.

~~~sh
shasum -a 256 -c SHA256SUMS
~~~

From a built Mathlib project with Lean 4.33.1 and Mathlib revision 0df444a360eaa60ab8c11dca51a86af692955474, run the checking script by its absolute path.

~~~sh
lake env sh /absolute/path/to/persistence/checks/recheck.sh
~~~

The script compiles with warnings treated as errors in a new directory. The [audit](checks/audit.py) checks the named declarations against their axiom reports. The original reports are included in the logs directory.

The papers use pdfLaTeX. Compile each source three times. With PyMuPDF installed, run the following command from the collection directory to produce a combined copy with bookmarks. Choose a new output path.

~~~sh
python3 checks/collect.py /path/to/new-copy.pdf
~~~
