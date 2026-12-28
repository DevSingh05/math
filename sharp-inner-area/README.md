# Sharp inner areas at fixed diameter and circumradius near the disk

Dev Pratap Singh · 28 December 2026 · Preprint

[Paper](Inner-Area.pdf) · [LaTeX](Inner-Area.tex) · [Lean supplement](Mixed.lean) · [Checksums](SHA256SUMS)

Move every supporting line inward by the same distance. Three suitably chosen contacts of a smallest enclosing circle constrain the shape that remains. The paper finds the largest possible remaining area and describes every equality case. At each depth the inner shape is unique up to isometry. At positive depths different outer bodies can give it. Requiring constant width leaves the maximum unchanged.

## A sharp bound for the Cheeger constant

Let $K$ be a planar convex body of diameter one and circumradius $1/2<R\le 27/50$. Theorem 1.1 gives the exact maximum $A_R(t)$ of the area left after erosion to depth $0\le t\le1/4$. The smallest possible Cheeger constant is $1/t_R$, where $A_R(t_R)=\pi t_R^2$. Both results remain sharp among bodies of constant width one.

The area problem at zero depth is classical. See [María A. Hernández Cifre](https://doi.org/10.1007/s00013-002-8297-y) on fixed diameter and circumradius. The new comparison concerns positive depths.

The [earlier nonagon paper](https://devsingh05.github.io/math/results/cheeger-nonagon/) disproved the proposed comparison. Here the sharp lower bound follows by retaining three suitably chosen contacts of a minimum enclosing circle throughout the erosion. At positive depth the maximizing inner shape is unique up to isometry. The outer body need not be unique.

## A certified example

For $R=27/50$ the [diameter and inradius bound](https://arxiv.org/pdf/2206.13158v3#page=14) with inradius at most $1-R$ gives a lower bound in $(4.07599047,4.07599048)$. The sharp minimum is in $(4.09204221,4.09204222)$. The improvement exceeds $0.01605173$. These intervals concern diameter one.

Run [Example.py](Example.py) with Python 3.10 or newer and ordinary assertions.

    python3 -B Example.py

The script encloses both roots by testing the signs of the area differences at reciprocal depths. For the earlier comparison it evaluates both feasible area candidates from [Delyon, Henrot and Privat, Theorem 1.5](https://doi.org/10.5802/aif.3484), scaling the unit-inradius slice to the stated inradius. For the sharp formula it brackets the first angle by monotonicity, then uses bisection for the second. Integer square roots, rational arithmetic, Machin’s formula and alternating Taylor bounds enclose all quantities. The geometric bounds and the root criteria are proved on paper.

## Reproduction

Run the following in this directory with TeX Live. The third pass should leave no undefined references.

```sh
pdflatex -no-shell-escape -halt-on-error Inner-Area.tex
pdflatex -no-shell-escape -halt-on-error Inner-Area.tex
pdflatex -no-shell-escape -halt-on-error Inner-Area.tex
```

With Lean 4.37.0 and [Mathlib at the tested revision](https://github.com/leanprover-community/mathlib4/tree/b19a33db3379b26e9dd8e640ee93c4f0548fca0a) available, run the following in that Mathlib checkout, adjusting the path.

```sh
lake env lean /path/to/Mixed.lean
```

Erosion.mixed_deficit checks the algebraic stability step from the mixed area, integral and parameter bounds. The geometric construction, integral estimates and Cheeger conclusion remain on paper. The axiom report lists only propext, Classical.choice and Quot.sound.

A separate AI review checked the proof and a clean build reproduced the paper. No journal peer review is recorded.

© 2026 Dev Pratap Singh. The paper and LaTeX source are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The verification code uses the repository’s MIT license.
