# The constant-width nonagon is a saddle for the Cheeger constant

Dev Pratap Singh · 28 December 2026 · Preprint

[Paper](Nonagon.pdf) · [LaTeX](Nonagon.tex) · [Lean supplement](Gap.lean) · [Checksums](SHA256SUMS)

Two proposed bounds compare a shape with a nine-arc body. At constant width they predict opposite inequalities. Move two opposite support lines together, preserving the width. When the body is eroded, one constraint becomes redundant and the opposite one still matters. The area of the inner body changes strictly, and the Cheeger constant moves in opposite directions for the two choices of sign.

## The two directions

Write $N_R$ for the width-one nonagon in Figure 18 of the [paper of Ftouhi, Masiello and Paoli](https://doi.org/10.1051/cocv/2024015). For each $1/2<R<3/\sqrt{28}$ there are arbitrarily small perturbations with

$$h(K_+)<h(N_R)<h(K_-).$$

The lower comparison in Conjecture 6.3 fails on the left. The upper comparison in the second clause of Conjecture 6.4 fails on the right. These are Conjectures 3 and 4 in the [preprint](https://arxiv.org/pdf/2206.13158v3#page=31). The diameter and width stay equal to one, the circumradius stays equal to $R$, and the inradius stays equal to $1-R$. The true extrema are still to be determined.

## Reproduction

Run the following in this directory with TeX Live. The third pass should leave no undefined references.

```sh
pdflatex -no-shell-escape -halt-on-error Nonagon.tex
pdflatex -no-shell-escape -halt-on-error Nonagon.tex
pdflatex -no-shell-escape -halt-on-error Nonagon.tex
```

With Lean 4.37.0 and [Mathlib at the tested revision](https://github.com/leanprover-community/mathlib4/tree/b19a33db3379b26e9dd8e640ee93c4f0548fca0a) available, run the following in that Mathlib checkout, adjusting the path.

```sh
lake env lean /path/to/Gap.lean
```

InnerGap.strict_change proves strict nesting from endpoint combinations, pointwise support comparisons and an attained strict inequality. The support construction, area argument and Cheeger theorem are on paper. The axiom report lists only propext, Classical.choice and Quot.sound.

A separate AI review checked the proof and a clean build reproduced the paper. No journal peer review is recorded.

© 2026 Dev Pratap Singh. The paper and LaTeX source are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The verification code uses the repository’s MIT license.
