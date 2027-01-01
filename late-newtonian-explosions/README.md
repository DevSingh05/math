# The limiting law of Newtonian launches that explode arbitrarily late

Dev Pratap Singh · 1 January 2027

Imagine throwing away every launch that lasts forever, then studying the longest-lived launches left. As the waiting time increases, the distribution of initial states approaches a law that gives full mass to launches that last forever.

This is a **conditional result** for six or more bodies in the plane or in space. The masses are positive computable numbers summing to one. The gravitational constant is one, and all initial position and velocity coordinates are independent standard normals. The lifetime ends at the first singularity.

## What changes in the limit

Proposition 2 assumes that the total finite-lifetime probability is Martin-Löf random relative to the halting problem, as asserted in Theorem 15.1 of [Paper IV](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Universal-computation-and-algorithmic-randomness-in-Newtonian-gravity-December-29-2026/paper.pdf). This suffices for weak convergence, concentration on forward complete launches and divergence of every positive moment taken over the finite lifetimes.

Theorems 1 and 4 use the stronger delay hypothesis in Section 3, drawn from Proposition 14.1 and Section 15.3 of Paper IV. One fixed affine normalization of the centered energy times squared angular momentum supplies binary digits to different programs. A uniform lower bound on launch probability must hold over every Borel subset of inputs to each program. The paper states the required assertion explicitly and does not independently verify the orbit construction.

The limiting law of this normalized scalar has all three types of mass on the interval from zero to one. It has dense atoms, an absolutely continuous component with density positive almost everywhere, and a singular continuous component charging a compact set of Hausdorff dimension zero. Moreover all systems satisfying the hypothesis agree on which Borel subsets of that interval have probability zero. Their numerical probabilities need not be identified to prove this.

## Why the last assertion needs a converse

A program can test for a delayed hit in a list of closed sets. This transfers measures defined by approximation errors to the same Newtonian distribution. To go back, the proof divides launch space into regular boxes and approximates a sequence of small measures by events on binary strings. The events can overlap. Counting how many occur and bounding their second moment lets the limiting sum recover the projected measure exactly on each box.

The error ratios come from [George Barmpalias and Andrew Lewis-Pye](https://doi.org/10.1016/j.jcss.2017.06.002) and [Joseph S. Miller](https://doi.org/10.1007/978-3-319-50062-1_39). The [companion paper on moving windows](https://devsingh05.github.io/math/results/newtonian-lifetimes/) fixes the observation time while enlarging a detector. In that experiment the limiting initial state almost surely explodes by the observation time.

## Reproduction and scope

Read [the paper](Late.pdf) or [the TeX source](Late.tex). A separate review checked the transfer, the closed-set argument at finite times, the lift of the absolutely continuous component to launch space and the converse counting argument. The gravitational input remains a preprint assumption. No specialist review.

Run in a fresh copy with Python 3.10 or later, latexmk and Lean 4.34.1. The manifest pins Mathlib at d13f23b723b8a846827a245b89c10fc7d3f11612.

    shasum -a 256 -c SHA256SUMS
    python3 -B check.py
    mkdir review-pdf
    (cd review-pdf && SOURCE_DATE_EPOCH=1798761600 FORCE_SOURCE_DATE=1 latexmk -pdf -halt-on-error -interaction=nonstopmode ../Late.tex)
    cd lean
    lake exe cache get $(awk '/^import / {print $2}' *.lean | sort -u)
    sh check.sh

[The finite checks](check.py) use exact arithmetic. They cover success probabilities in eighths with total below one on five trials, counts for all triples of events on four equiprobable outcomes, and the sparse free-digit example through depth 512.

[Tails](lean/Tails.lean) checks the limit argument for converging finite sums with a uniform weighted remainder bound. [Blocks](lean/Blocks.lean) proves the scalar product estimates, including the quadratic remainder and ratio limit for nonnegative trial probabilities summing to less than one. The [axiom report](lean/axioms.txt) uses only propext, Classical.choice and Quot.sound. These are selected parts of the argument. The probability spaces, computability, dynamical hypotheses and measure classification are treated on paper.
