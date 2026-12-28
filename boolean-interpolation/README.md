# Boolean interpolation with arbitrary lower coefficients

Dev Pratap Singh · 28 December 2026 · Preprint

[Paper (PDF)](Interpolation.pdf) · [LaTeX](Interpolation.tex) · [References](Interpolation.bib) · [Checksums](SHA256SUMS)

## A game on 32 bits

Take two lists of 3,038 homogeneous quartics in 32 binary variables. Pick a nonempty subset of each list and add up its terms modulo two. This gives you two quartics. Now add any polynomial of degree at most three to each one. Can you make sure the answers are never both one?

Section 4.1 shows that the lists can be chosen so that you cannot. In fact, each of the four answers 00, 01, 10 and 11 occurs on more than 4,194,304 inputs, whatever you pick. The lists are bases of two spaces. The proof establishes their existence without enumerating them.

## The general bound

On $w$ bits of total weight $D$, let $d=\lfloor D/2-2\sqrt w\rfloor$. Give ordinary bits weight one and let the total weight of the other bits be $o(\sqrt w)$. For all sufficiently large $w$, Theorem 1 supplies two spaces of weighted degree-$d$ components, each of dimension at least $2^w/(250000\sqrt w)$. Choose a nonzero component from each and fill in every lower coefficient independently in any way. Each output pair occurs on more than $1/1024$ of the cube.

The proof counts each bad pair of highest-degree components once, even if many choices of the lower terms make it fail. On a slice of the cube, the remaining coefficients are themselves polynomials in the fixed variables. Interpolating those coefficients in order and applying the entropy chain rule gives a bound on the number of bad pairs.

The dimension has the largest possible order for one layer. The paper leaves the optimal density constant open. Section 7 gives a conditional application to entropy profiles in number fields. The finite theorem does not depend on that application or on the separate group enumeration estimate.

## Reproduce the checks

Run the following commands from this directory with Python 3.10 or later. They use only the standard library.

```sh
python3 -I checks/examples.py
python3 -I checks/constants.py
python3 -I checks/interpolation.py
python3 -I checks/boundary.py
```

The [finite examples](checks/examples.out.txt) give the numerical bounds in Section 4.1. The [constant checks](checks/constants.out.txt) use rational inequalities. The [interpolation tests](checks/interpolation.out.txt) evaluate entropy inequalities on small cubes. The [boundary tests](checks/boundary.out.txt) check the complementary-degree result. The general proof is in the paper.

## Build the PDF

The self-contained source includes the bibliography. With a standard TeX Live installation, run the following in a fresh directory containing Interpolation.tex.

```sh
pdflatex -halt-on-error Interpolation.tex
pdflatex -halt-on-error Interpolation.tex
pdflatex -halt-on-error Interpolation.tex
```

© 2026 Dev Pratap Singh. The paper and LaTeX source are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Please cite the author, title and [result page](https://devsingh05.github.io/math/results/boolean-interpolation/) and indicate changes when adapting the work. The verification programs use the repository’s MIT license.
