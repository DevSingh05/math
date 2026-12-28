# What was checked for the two-step theorem

[Main note](README.md) · [Zero entropy](Zero.md) · [Complete bundle](https://devsingh05.github.io/math/progression-structures/joint/Joint.zip) · [Checksums](SHA256SUMS)

The nine notes are written proofs for review. No external peer review. The checks below cover 45 selected statements in 13 Lean files, with the axiom reports recorded in the bundle. They do not formally verify any of the complete discrepancy theorems.

## The joint divisor argument

- [Centres](lean/Centres.lean) proves that some vertex lacks one colour, given alignment and separation of short walks. [Removal](lean/Removal.lean) passes these hypotheses to induced graphs and verifies that the choices create no forbidden same-colour pair.
- [Discrete](lean/Discrete.lean) checks the interval separation and one-eighth probability bound for the eight schedules given the scale inequalities.
- [GapTree](lean/GapTree.lean) bounds the weight of a selection in a binary tree. [Valuations](lean/Valuations.lean) constructs the tree from separated lists of valuations and checks the total charge for a finite probability space, including choices made after the gaps are known.
- [Roots](lean/Roots.lean) checks the graph argument with multivalued relations. [Single](lean/Single.lean) checks the integer determinant, coefficient comparison and denominator sum in the shorter nonlinear proof.
- [Splitting](lean/Splitting.lean) checks four supporting inequalities in the high-entropy rounding proof.

The prime estimates, height bounds, verification of the arithmetic hypotheses, resultants, spectral input, Gaussian comparison, full rounding argument and classification of exceptional lists are mathematical arguments in the papers.

## Zero entropy

- [Return](lean/Return.lean) and [Circle](lean/Circle.lean) check nine statements on returns, sums of frequencies and dimension bounds.
- [Transfer](lean/Transfer.lean), [Jets](lean/Jets.lean) and [Example](lean/Example.lean) check the algebraic iteration of differences, closed-path calculations, stabilization and the example modulo seven.

The dynamical and analytic arguments, identification of the relevant subspaces and the full substitution test are outside Lean.

## Reproduction

Use Lean 4.33.1 and a built Mathlib at revision `0df444a360eaa60ab8c11dca51a86af692955474`. Use Python 3.10 or later with assertions enabled. From the Mathlib project run

~~~sh
lake env sh /absolute/path/to/joint/checks/recheck.sh
~~~

The [script](checks/recheck.sh) builds in a new directory, checks the recorded dependencies and runs both Python tests. [GapDemo](checks/GapDemo.py) enumerates the 64 legal ways to finish the example on the website and compares the weighted tree rule with a direct search over 24,576 subsets. [StepTest](checks/StepTest.py) checks 30 fixed-step examples and compares 364 compressed tile updates with direct substitution. The [example log](logs/GapDemo.log) and [step-test log](logs/StepTest.log) show the results.

To test another growing primitive substitution, put the replacements and sign strings in a JSON file. For instance

~~~json
{"rules":{"a":"ab","b":"ba"},"codes":{"a":"+","b":"-"}}
~~~

From the extracted bundle run

~~~sh
python3 checks/StepTest.py rules.json 1 2 3 4
~~~

The program determines boundedness independently for each requested step. The upper bound printed in bounded cases is a certificate and can be loose.

Compile each file under `source` with three passes of pdfLaTeX. Keep the PDFs side by side. To make a bookmarked reading copy with internal cross-references use [collect.py](checks/collect.py) with PyMuPDF and a fresh output path.

~~~sh
python3 checks/collect.py /new/path/Reading.pdf
~~~
