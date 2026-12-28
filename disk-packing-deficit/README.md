# The sum of disk radii in a square at every large packing size

Dev Pratap Singh · 28 December 2026 · Preprint

[Paper](Disk-Packing.pdf) · [LaTeX](Disk-Packing.tex) · [Lean supplement](Cube.lean) · [Checksums](SHA256SUMS)

How large can the sum of the radii be if the disks may have different sizes? The deficit is the gap between the hexagonal benchmark and the best sum. A random square cut finds a region where the number of disks can be adjusted cheaply. This extends the zigzag wall construction from selected counts to all large counts.

## The bound

Let $S(n)$ be the supremum of the sum of the radii of $n$ positive-radius disks with disjoint interiors in the unit square. Set $D(n)=\sqrt{n/(2\sqrt3)}-S(n)$. Then

$$D(n)\le\frac{3-\sqrt3}{12}+O(n^{-1/10}).$$

[Jean-René Denoual, version 13](https://doi.org/10.5281/zenodo.24800953) proved the corresponding upper bound on the limit inferior. His construction supplies the starting packings. Theorem 1.2 proves $|D(n+h)-D(n)|\le C h^{2/3}/\sqrt n$ for all positive integers $n,h$ with an absolute constant $C$. This transfers the estimate to every sufficiently large count. Neither convergence nor optimality of the wall cost follows.

## Reproduction

Run the following in this directory with TeX Live. The third pass should leave no undefined references.

```sh
pdflatex -no-shell-escape -halt-on-error Disk-Packing.tex
pdflatex -no-shell-escape -halt-on-error Disk-Packing.tex
pdflatex -no-shell-escape -halt-on-error Disk-Packing.tex
```

With Lean 4.37.0 and [Mathlib at the tested revision](https://github.com/leanprover-community/mathlib4/tree/b19a33db3379b26e9dd8e640ee93c4f0548fca0a) available, run the following in that Mathlib checkout, adjusting the path.

```sh
lake env lean /path/to/Cube.lean
```

DiskCut.cube_bound proves the third-moment estimate from the weight, area and near-optimality bounds. The geometry, random cut and transfer to all counts are on paper. The axiom report lists only propext, Classical.choice and Quot.sound.

A separate AI review checked the proof and a clean build reproduced the paper. No journal peer review is recorded.

© 2026 Dev Pratap Singh. The paper and LaTeX source are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The verification code uses the repository’s MIT license.
