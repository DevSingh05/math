# A sharp matching bound for the Steiner lengths of tetrahedral faces

Dev Pratap Singh · Manuscript dated 25 December 2026 · Preprint · [Hexagon 2612.09457v1](https://hexagonmath.org/2612.09457v1)

[Paper (PDF)](Steiner-Matching.pdf) · [LaTeX](Steiner-Matching.tex) · [Source ZIP](Steiner-Matching-Hexagon.zip) · [Checksums](SHA256SUMS)

## What does the square tell us?

Choose any four points. Leave one out and join the other three by a shortest network, allowing a new junction. Repeat for each omitted point. Write $B$ for the total length of the four networks. Let $V$ be the first intrinsic volume of the convex hull and $M$ the least total length of the three possible pairings of the four points.

Theorem 1.1 proves

$$
B+\left(4-2\sqrt{2+\sqrt{3}}\right)M\le 4V.
$$

For a unit square, $V=M=2$ and each network has length $\sqrt{2+\sqrt{3}}$. Increasing the coefficient by any positive amount would violate the inequality on that square. Lifting one corner a small distance makes a nondegenerate tetrahedron whose ratio $(4V-B)/M$ approaches the same constant.

Equality holds for squares and for two coincident pairs, including four coincident points. Corollary 5.1 applies to Euclidean spectral points for four overlapping tensor formats. The argument leaves the unrestricted asymptotic rank question open.

## Build the PDF

The two figures and the bibliography are included in the LaTeX source. In a TeX Live installation with AMS, MathPazo, TikZ, microtype and hyperref, run

```sh
pdflatex -halt-on-error Steiner-Matching.tex
pdflatex -halt-on-error Steiner-Matching.tex
```

## Check the examples and numerical estimates

Run both programs from this directory. The [geometric examples](checks/check_matching.py) require Python 3 and NumPy. The [rational estimates](checks/check_margins.py) use the Python standard library.

```sh
python3 checks/check_matching.py
python3 checks/check_margins.py
```

- [Geometric results](checks/expected.txt) cover all 24 labellings of the square, a larger coefficient that fails on the square, two coincident pairs, a regular tetrahedron, six lifted squares and 300,000 sampled tetrahedra. Floating-point results can vary in the last digits.
- [Rational bounds](checks/margins.txt) check numerical inequalities used in the proof, including the lower bound on a second derivative and the upper bound in the spherical estimate.

The general inequality and the classification of equality cases rely on the written proof. Neither script formally verifies the theorem.

© 2026 Dev Pratap Singh. The article, LaTeX source and figures are distributed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The verification scripts use the repository’s MIT licence.
