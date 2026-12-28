# A sharp aspect ratio for square partitions with bounded boundary complexity

Dev Pratap Singh · 28 December 2026 · Preprint

[Paper](Square-Partitions.pdf) · [LaTeX](Square-Partitions.tex) · [Integer certificate](Check.py) · [Checksums](SHA256SUMS)

Divide the square into convex polygons. Each side can meet up to six pieces along intervals of positive length, including the corner pieces. Each boundary piece can have up to six edges. Bounds on the two disk centers constrain the angles from both ends of a side. A partition with 92 pieces attains the resulting exact minimum.

## The exact value

For each piece take the radius of its smallest enclosing disk divided by the radius of its largest inscribed disk. Proposition 3.1 specifies the optimum $R$ for the two boundary restrictions by a unique root in a stated box. Its enclosure is

$$1.29832127879608<R<1.29832127879609.$$

The lower bound allows arbitrary interior complexity. Mirela Damian and Joseph O’Rourke supplied the [layout](https://arxiv.org/pdf/cs/0304023v2#page=13). [Alec Kriebel](https://github.com/AlecKriebel/Math/pull/1325) predicted the value numerically and certified a ratio below 1.298322. The new result gives exact attainment and a matching lower bound across all layouts under both restrictions.

[Kish’s 92-piece example](https://hexagonmath.org/2612.06099v1) has a smaller ratio and boundary octagons. The present theorem makes no unrestricted record claim.

## Reproduction

Run the following in this directory with TeX Live. The third pass should leave no undefined references.

```sh
pdflatex -no-shell-escape -halt-on-error Square-Partitions.tex
pdflatex -no-shell-escape -halt-on-error Square-Partitions.tex
pdflatex -no-shell-escape -halt-on-error Square-Partitions.tex
```

From this directory run [Check.py](Check.py) with Python 3.10 or newer, using ordinary assertions.

    python3 -B Check.py

The checker isolates the root, tests the supporting inequalities and verifies the construction with 92 faces, 185 vertices and 276 edges. All interior witnesses give ratios below 1.29. The edge joins, closure of the boundary hexagons and the propagation argument use the written proof. The illustration uses rounded coordinates and plays no role in these checks.

A separate AI review checked the proof and a clean build reproduced the paper. No journal peer review is recorded.

© 2026 Dev Pratap Singh. The paper and LaTeX source are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The verification code uses the repository’s MIT license.
