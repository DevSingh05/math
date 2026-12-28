# Sharp inner areas at fixed diameter and circumradius in two ranges

Dev Pratap Singh · 28 December 2026 · Second edition

[Paper](Inner-Area.pdf) · [LaTeX](Inner-Area.tex) · [Checksums](SHA256SUMS) · [First edition](https://github.com/DevSingh05/math/blob/7ac09c2e38162b3e67f7ff241c47a2bea61f1b1e/sharp-inner-area/Inner-Area.pdf)

## Where the formulas are sharp

Let $K$ be a planar convex body of diameter one and circumradius $R$. After removing a boundary layer of thickness $t$, how large can the remaining area be?

For every $0\le t\le 1/4$, the equilateral formula now holds through $R=0.56$, up from $0.54$ in the first edition. The depth-dependent range in Theorem 1.1 is larger. The proof repairs the curvature on overlaps between neighboring angular intervals.

At the other end of the possible radii, Theorem 7.1 gives the sharp formula all the way to $1/\sqrt3$. The maximizing triangle of circumcircle contacts has two sides of length one. The change of optimal shape begins before the equilateral construction loses its free arcs.

## Cheeger minimum

The exact minimum is determined for $1/2<R\le0.5618$ and $R_\dagger\le R\le1/\sqrt3$, with

$$0.57149580470<R_\dagger<0.57149580471.$$

At $R=0.56$ the sharp value lies between 4.22222265 and 4.22222266. At $R=0.572$ it lies between 4.33231107 and 4.33231108. Section 10 compares the values with bounds derived from the earlier results of Alexandre Delyon, Antoine Henrot, Yannick Privat, Ilias Ftouhi, Alba Lia Masiello, Gloria Paoli and Beniamin Bogosel.

Every minimizer has exactly three circumcircle contacts. For $0.5646918\le R<1/\sqrt3$ those contacts cannot form an equilateral triangle. The classical nonagon fails to minimize the Cheeger constant throughout $1/2<R<1/\sqrt3$. This completes the lower comparison studied in the [earlier nonagon paper](https://devsingh05.github.io/math/results/cheeger-nonagon/).

Section 9 gives a finite candidate description for every radius. The maximizing inner body for fixed contacts is unique and uses at most nine circular arcs. The description leaves the winning triples in the intermediate range to be determined.

## Reproduction

From this directory run Python 3.10 or newer with assertions enabled. All three programs use the standard library.

    python3 -B Caps.py
    python3 -B bracket.py
    python3 -B Witness.py

- [Caps.py](Caps.py) checks the overlap inequality by integer interval arithmetic. It verifies 23 rectangles for core separation and 559 for the loss estimate.
- [bracket.py](bracket.py) checks both Cheeger ranges and the comparisons at the two specified radii by rational enclosures.
- [Witness.py](Witness.py) checks the cut construction below the transition. The paper proves why the vertices, wedges and area bounds suffice.

With Lean 4.37.0 and [Mathlib at the tested revision](https://github.com/leanprover-community/mathlib4/tree/b19a33db3379b26e9dd8e640ee93c4f0548fca0a), run the following from that Mathlib checkout, adjusting the path.

    lake env lean /path/to/Overlap.lean

[Overlap.lean](Overlap.lean) verifies the last algebraic implications in the stability argument. In the notation of Proposition 5.1 take $B=q^2x^2U$, $C=m^2e^2U$, $T=|M|$, $J=|K_t|$ and $d=D_G$. The quantity $S$ is the odd gain less the even and overlap costs. In the second lemma take $W$ to be one quarter of the bound on $D_G^2$. The geometric and integral estimates and the interval calculations are hypotheses of these implications. Only propext, Classical.choice and Quot.sound occur in the axiom reports.

To typeset the paper, run the following three times with TeX Live.

    pdflatex -no-shell-escape -halt-on-error Inner-Area.tex

Separate AI reviews checked the proofs and prior work. Independent calculations verified the finite inequalities, cut construction and numerical brackets. No journal peer review is recorded.

© 2026 Dev Pratap Singh. The paper and LaTeX source are available under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The verification code uses the repository’s MIT license.
