# Five sharp scales for the Weyl tensor at a smooth Cauchy horizon

Dev Pratap Singh · 1 January 2027

[Paper](Weyl.pdf) · [TeX](Weyl.tex) · [Local Lean proofs](lean) · [Axiom reports](lean/axioms.txt) · [Finite checks](check.py)

How much can a freely falling observer's entire curvature record change immediately after crossing a smooth horizon? The electric and magnetic matrices together have ten independent real components. In a frame aligned with the optical generator they combine into five complex coordinates.

## Main result

Theorem 1 gives matching upper and lower bounds on the whole attainable set. Fix the earlier slice and the smooth local experiment in [Vacuum gravitational collapse I, Section 7](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Vacuum-gravitational-collapse-I-Failure-of-weak-and-strong-cosmic-censorship-in-vacuum-December-30-2026/paper.pdf#page=42). Take proper time $t$ from crossing and a small ball of radius $r$ in the raw $H^a\times H^{a-1}$ data norm. For a fixed highest derivative order $m$ take an integer $a\ge m+40$. The component of index $j$ in the derivative of order $k$ has scale

$$r t^{a-3+j/2-k},\qquad 0\le j\le4,\quad 0\le k\le m.$$

Every simultaneous choice of changes within a small constant times these scales is attained exactly. Every admissible input in the ball gives changes bounded by a larger constant times the same scales. At order 40 for the matrix itself the powers are 37, 37.5, 38, 38.5 and 39. The cost of a linear right inverse for the unscaled array is comparable to $t^{1-a}$.

The hypotheses include smooth one-way passage, the short chart, the fixed positive time separation of the earlier slice, the support margin, directed correction and local Cauchy estimates. Constants can be uniform on compact smooth sets of bases and compact interior launch boxes. Use the base rotation at the event for both parallel frames and keep it fixed when differentiating. The lower construction localizes the raw input in depth. The correction can extend deeper.

The [preceding paper](https://devsingh05.github.io/math/results/vacuum-separation/) studied the electric part. The new result controls both parts and all the listed derivatives at the same time. Optimizers may vary with the time. For two preassigned smooth futures the difference still vanishes to every order at crossing.

## Other consequences

Proposition 5 gives the exact outer spectral radius for the ideal coefficient box. With coordinate radii $R h^j$ the maximum is $(2+2\sqrt5)Rh^2$. Every trace-free triple of complex numbers of moduli at most $2Rh^2$ occurs. For the physical data ball, Corollary 6 gives the scale $r t^{a-2-k}$ for the spectrum of the increment in row $k$, with experiment-dependent constants.

Theorem 7 compares scalar invariants evaluated in the two futures. Write $b_j$ for the background coefficients, $h=\sqrt t$ and $R=rt^{a-3}$. The change in the quadratic invariant fills a disk up to constants of size

$$R\max_j h^j|b_{4-j}| + R^2h^4.$$

A zero background Weyl tensor leaves just the second term. A nonzero background with vanishing quadratic invariant can still have a first-order response.

## How to check the proof

The fixed null cone and local wave kernel give different costs for depth, lateral and generator derivatives. The Bianchi equations propagate that bound through four transverse equations. Directional changes of the frame mix only adjacent coordinates to first order. The lower construction packs localized data around five ray directions. A different compact profile selects each prescribed derivative. Comparing the same centers at two widths lets the upper estimate control the narrow packets even in the weakest component.

* [Cap](lean/Cap.lean) and [Cone](lean/Cone.lean) prove the trace estimate and differentiated graph bounds from geometric size and energy hypotheses. Cap is reused from [the earlier release](https://github.com/DevSingh05/math/tree/a39f72fa1699b4efe0188ebee7cfcffe30472b8a/vacuum-separation/lean).
* [Transport](lean/Transport.lean) checks the projected Bianchi equations, signs, boost, rotation and connection action. [Cascade](lean/Cascade.lean) proves the four gains from the initial bound and transverse recurrence. [Band](lean/Band.lean) proves the parallel-frame derivative estimates under its frame ODE and input bounds.
* [Probe](lean/Probe.lean) gives the polarization algebra. [Profile](lean/Profile.lean) proves the existence of a smooth localized seed and verifies its plane derivatives. [Packets](lean/Packets.lean) checks error arithmetic and averaging. [Narrow](lean/Narrow.lean) proves the interpolation inequality, weight conversions and exponent estimates.
* [Frame](lean/Frame.lean) and [Jets](lean/Jets.lean) give the real inverse, including both phases at every slope. Weyl.Jets.reachable uses the fixed-point argument in [Sharp](lean/Sharp.lean), adapted from the earlier paper. It assumes the scaled column approximations and costs, support under synthesis, upper bound and Lipschitz remainder estimate.
* [Spectrum](lean/Spectrum.lean), [Roots](lean/Roots.lean) and [Disk](lean/Disk.lean) verify the matrix identities, sharp spectral box calculation, realization of triples and the quadratic disk bounds. [Realize](lean/Realize.lean) checks the change to proper-time weights, the weakest-component obstruction and the row-zero consequences under the box hypotheses.

The 161 reports cover all 146 theorems and 15 definitions, with just propext, Classical.choice and Quot.sound. These are partial formal checks. The spacetime analysis, including the kernel representation, the PDE estimates, the actual geometric packet construction and the identification with the formal hypotheses, is written mathematics. The simultaneous spectral application across rows uses a written rescaling. No specialist peer review.

## Reproduction

In a fresh extraction use Python 3.10 or newer, latexmk, Lean 4.34.1 and the included Mathlib manifest at d13f23b723b8a846827a245b89c10fc7d3f11612.

    shasum -a 256 -c SHA256SUMS
    python3 -B check.py
    mkdir review-pdf
    (cd review-pdf && SOURCE_DATE_EPOCH=1798761600 FORCE_SOURCE_DATE=1 latexmk -pdf -halt-on-error -interaction=nonstopmode ../Weyl.tex)
    cd lean
    lake exe cache get $(awk '/^import Mathlib\./ {print $2}' *.lean | sort -u)
    sh check.sh > local-report.txt
    python3 -B audit.py local-report.txt

The Lean script treats warnings as errors. It creates a fresh directory named proof-build. Supply a new relative path for another run. The Python tests use exact integer and rational arithmetic for 1,024 matrix tuples, 225 directions, 24 distinct widths, a singular slope list and 1,585 connection and derivative comparisons. They do not simulate gravitational collapse.
