# The minimum Nieuwland number among tetrahedra

[Paper](Tetrahedron.pdf) · [LaTeX](main.tex) · [Figure](shadows.pdf) · [Formal proof](Lean/Passage.lean) · [Verification record](Lean/Verification.txt) · [Standalone checks](Tetrahedron-checks.zip)

How large a copy of a tetrahedron can slide through a straight tunnel in the original without turning? The answer depends on its shape. The regular tetrahedron gives the smallest possible limit.

## The bound

Let $T$ be a nondegenerate tetrahedron with shortest edge $\ell$ and longest edge $d$. Its Nieuwland number $\nu(T)$ is the supremum of the positive enlargement factors admitting such a passage with positive clearance. Theorem 1.1 gives

$$
\nu(T)\ge 2\sqrt{3}-\sqrt{6}+\frac{1-\ell/d}{3700}.
$$

The regular tetrahedron has limit $2\sqrt{3}-\sqrt{6}$, about 1.014612. Every nonregular tetrahedron admits a passage at this exact scale. The regular tetrahedron admits every smaller positive scale, but has no clearance at its limit.

## The question

Bence Hervay [proved the value for the regular solid](https://doi.org/10.5281/zenodo.24564757) and [conjectured that it was the minimum among four-vertex solids](https://bence.io/research/first-hypernopert-and-sub-projects/#the-lowest-nieuwland-numbers-with-4-5-and-6-vertices). Raj Gosain and Benjamin Grimmer [gave the regular pose](https://doi.org/10.1080/00029890.2026.2662830). The global bound above proves the four-vertex case and quantifies the gain from unequal edges. The five- and six-vertex questions are separate.

## How the proof works

Looking along a tunnel turns the passage into a question about one shadow fitting inside another. Near the regular shape, a tilt and a roll balance two contacts. For more distorted tetrahedra, an affine map that stretches a plane certifies a passage. The squared-length test is linear in the six squared edge lengths, so a single witness can cover a continuous region of shapes.

The proof also derives the regular upper bound by reducing a variance inequality to matrices with at most six positive entries.

## Checking the finite calculations

Download [Tetrahedron-checks.zip](Tetrahedron-checks.zip) and extract the files into one folder. From that folder run the following with Python 3.10 or later. Only the standard library is required.

```sh
python3 check_far.py
python3 middle_check.py
```

The [first script](anc/check_far.py) reads [coverage.log](anc/coverage.log) and checks all 150 roots and 44,982 leaves of Proposition 5.1. The [second](anc/middle_check.py) checks the 80 corner tests printed in Section 4. The formal proof uses a separate 480-test subdivision, counting repetitions.

## Verification

[The main Lean statements](Lean/Passage.lean) cover the minimum, equality and strict endpoint. [The lower bound](Lean/Lower.lean) includes the stability term. [The matrix comparison](Lean/MatrixAudit.lean) gives the corresponding result for full-dimensional four-point sets. The outer certificate has 44,982 terminal regions checked by kernel reduction.

The [submission archive](Tetrahedron-Hexagon.zip) includes a complete Lean project in `anc/Lean`. It groups the 77 certificate batches into 26 files. The [Lean supplement](Lean-supplement.zip) and the source directory keep one file per batch. Both arrangements contain the same proof declarations.

For the submission archive, enter `anc/Lean` and use the recorded toolchain with the pinned mathlib dependency. Run `lake update`, `lake exe cache get`, then `python3 -B build.py --out checked` followed by `python3 -B inspect_proof.py checked`. Use a fresh output directory. See the [build instructions](Lean/README.md) for the exact versions, replay commands and negative tests. The formal statements have been checked. No external peer review is recorded.
