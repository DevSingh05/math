# Joint local dimensions in the phase space of late Newtonian explosions

Dev Pratap Singh · 1 January 2027

[Paper](Phase.pdf) · [TeX](Phase.tex) · [Lean theorem reports](lean/axioms.txt)

Six bodies in space have 36 initial position and velocity coordinates. For the limiting distribution of launches selected by late finite explosions, a normalized conserved quantity can have lower local dimension zero and upper local dimension one. Consider all such conserved values in any open subinterval of its normalized range. The corresponding joint set in launch space has Hausdorff dimension 35 and packing dimension 36 under the delay hypothesis. The value of the conserved quantity varies across this set.

## What is proved

There are n bodies, each moving in dimension d, with positive computable masses summing to one and gravitational constant one. Use independent standard normals for all initial coordinates and stop at the first singularity. Assume at least six bodies and dimension two or three. Write $D=2nd$.

Theorem 1 takes any pair $0\le a\le b\le1$ of lower and upper local exponents for the scalar law. Require the exponents of both the full launch law and its singular continuous part to be $D-1+a$ and $D-1+b$. The joint set has Hausdorff dimension $D-1+a$ and packing dimension $D-1+b$. These equalities persist on requiring forward complete launches random for both measures specified in Theorem 1, with their indicated oracles. Corollary 6 gives simultaneous description-length rates.

The [scalar paper](https://devsingh05.github.io/math/results/late-law-spectrum/) already gives the scalar spectrum and a comparison of distributions in launch space. A prescribed pair can have probability zero under a distribution of exponents. The new step tests the volume of the remaining launch coordinates at the scalar values used to witness that pair. One level of this test gives a positive-volume section. The lower bound uses a singular restriction on a smaller coordinate box. The upper bound uses the full law on a larger one.

## Inputs and review

The paper assumes programmable delays as stated in Section 2. The assumption is drawn from [Paper IV, Proposition 14.1 and Section 15.3](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Universal-computation-and-algorithmic-randomness-in-Newtonian-gravity-December-29-2026/paper.pdf) through the [late-lifetime preprint](https://devsingh05.github.io/math/results/late-newtonian-explosions/). It requires the same scalar normalization before choosing the program and a compact comparison for every Borel subset after choosing it. That orbital construction has not been independently verified here.

[Julien Barral](https://doi.org/10.24033/asens.2274) gave joint spectrum formulas for constructed measures. The law, the specified projection and the two randomness conditions matter here. We use Antonín Kučera’s coding method as reviewed by [André Nies](https://www.cs.auckland.ac.nz/~nies/papers_till_09/NiesICALP09.pdf), and [C. Tricot’s countable-cover characterization](https://doi.org/10.1017/S0305004100059119) of packing dimension.

Separate reviews checked the geometry, computability of chart masses, null sets, the two test inequalities and the passage from transverse sections to the dimensional witness. A separate build checked the Lean proofs. No specialist peer review. We make no claim that the band above $D-1$ exhausts all possible exponents for the launch law without a prescribed scalar condition.

## What Lean checks

Start with [Spectrum.phase_spectrum](lean/Spectrum.lean). Its inputs include a chart, two compared measures, a product sample with a positive set of pairs, a lift of those pairs with a specified auxiliary property, lower bounds on closed chart cells and the digit estimates. It derives the two dimension equalities. The auxiliary property in the application consists of the scalar, regularity, completeness and randomness requirements. It need not include the desired phase exponents.

* [Sections](lean/Sections.lean) and [Alignment](lean/Alignment.lean) give the measured section test, the cost of pulling back a test, alignment, face comparisons and a positive product witness from a countable family.
* [Combined](lean/Combined.lean) constructs a control tape for an arbitrary message from finite approximations to a positive closed class. [Digits](lean/Digits.lean) and [Frequencies](lean/Frequencies.lean) give the digit frequencies, using the alternating-block argument from the scalar paper.
* [Geometry](lean/Geometry.lean) checks the signed dyadic grid, overlap, product-cell bound and chart estimates. [Dimension](lean/Dimension.lean), [BallRates](lean/BallRates.lean) and [Lift](lean/Lift.lean) pass from displaced scales to both local dimensions at all real logarithmic scales.
* [Lower](lean/Lower.lean), [Upper](lean/Upper.lean), [UpperRates](lean/UpperRates.lean), [Packing](lean/Packing.lean) and [Exact](lean/Exact.lean) use the Hausdorff dimension from Mathlib and the modified upper box convention for packing dimension. [Nonvacuity](lean/Nonvacuity.lean) supplies an explicit example on a line in the plane.

The equivalence of the packing convention with packing dimension, effective enumeration, randomness theory, construction of the chart witness for the gravitational problem, and the complexity corollary are written arguments. The formalization checks 111 theorems, including auxiliary lemmas, and one definition. Only propext, Classical.choice and Quot.sound occur in the audit.

## Reproduction

In a fresh extraction, use Python 3.10 or newer, latexmk and Lean 4.34.1 with the included manifest pinning Mathlib d13f23b723b8a846827a245b89c10fc7d3f11612.

    shasum -a 256 -c SHA256SUMS
    python3 -B check.py
    mkdir review-pdf
    (cd review-pdf && SOURCE_DATE_EPOCH=1798761600 FORCE_SOURCE_DATE=1 latexmk -pdf -halt-on-error -interaction=nonstopmode ../Phase.tex)
    cd lean
    lake exe cache get $(awk '/^import Mathlib\./ {print $2}' *.lean | sort -u)
    sh check.sh > local-report.txt
    python3 -B audit.py local-report.txt

The proof script treats warnings as errors and writes to a new directory called proof-build. Pass a new relative directory name for a further run. The exact finite checks exercise 7,537 decoder lists, 26,934 signed-grid incidences, 8,649 section tests and 33,280 digit-block cases. They do not simulate or certify Newtonian trajectories.
