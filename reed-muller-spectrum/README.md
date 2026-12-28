# Why 642 is missing and 690 occurs

Dev Pratap Singh · 28 December 2026 · First edition

[Paper](Spectrum.pdf) · [LaTeX](Spectrum.tex) · [Checksums](SHA256SUMS)

## A question about 16 bits

An eight-variable product can be 1 on exactly 256 of the 65,536 inputs to a Boolean polynomial in 16 variables. Now allow every term of degree at most eight, with arithmetic modulo two. Can the number of ones be exactly 642?

No. Try adding four at a time. The first count that works is **690**. The missing counts in that progression are 642, 646, 650, 654, 658, 662, 666, 670, 674, 678, 682 and 686. This statement leaves multiples of four alone.

## Three flats give the endpoint

Split the 16 coordinates into four blocks of sizes 5, 3, 3 and 5. Let A allow the first and second blocks to vary, B the first and third, and C the second and fourth. In each case set every other coordinate to zero. Each flat has 256 points and its indicator has degree eight.

Add the three indicators modulo two. The pairwise intersections have sizes 32, 8 and 1. All three meet at the origin. The support size is

$$
3\cdot256-2(32+8+1)+4=690.
$$

Ruling out all the smaller candidates takes most of the proof.

## Which question does this answer?

[Yueying Lou and Qichun Wang](https://arxiv.org/pdf/2610.36687#page=16) asked about the case $c=8$ of their Conjecture 1. The exclusion of 642 gives a counterexample for every $n\ge16$. More generally, for $c\ge7$, $n\ge2c$ and $D=2^c$, the first weight above $5D/2$ congruent to two modulo four is $11D/4-14$. Lou and Wang proved the case $c=7$.

The interval in the [Carlet–Solé preprint](https://arxiv.org/pdf/2301.13497#page=11) starts at $3D$. The result leaves that prediction and Lou and Wang’s Conjecture 2 open.

## Checks

The [verification program](checks/gap_checks.py) checks 98,216 arithmetic cases from the induction and constructs the endpoint through $c=18$. It checks all the signed balance conditions and degrees directly for $c=7,8,9$. The proof uses the low-weight classification of Kasami and Tokura. [Output](checks/gap_checks.out.txt)

Run this program from the source directory with Python 3.10 or later. Only the standard library is required.

```sh
python3 -I checks/gap_checks.py
```

## Build and cite

The bibliography is included in the source. Run `pdflatex -halt-on-error Spectrum.tex` three times in a fresh directory with TeX Live. The [result page](https://devsingh05.github.io/math/results/reed-muller-spectrum/) links the paper and its citation.

© 2026 Dev Pratap Singh. The paper and LaTeX source are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The verification programs use the repository’s MIT license.
