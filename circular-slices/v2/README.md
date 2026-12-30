# Sharp root counts in circular regions and two moments of an odd sample

Dev Pratap Singh · Second edition · 30 December 2026

[Paper](Circle.pdf) · [LaTeX](Circle.tex)

[Debus, Riener and Schabert, Question 3.1](https://arxiv.org/pdf/2402.05905v3#page=13) asks what becomes of the local extreme points of a coefficient slice when the roots lie in a circular region. Their Theorem 1.8 gives two root counts in a half-plane. Moving the boundary onto a circle costs one extra boundary point.

## The second-moment region

The first edition gave the sharp maximum modulus. **Theorem 6.1** now determines the full complex region. For an odd sample of $n=k+1$ unit complex numbers with $k$ even and at least four, rotate the sum to $r$ real with $0<r<1$. Write $w$ for the sum of the squares after rotation. The sample exists precisely when

$$
(1-rz)\big(kz^2+2(r-z)^2-kw\big)-k^2z(z-r)=0
$$

has a root in the closed unit disk. At $r=0$ and $r=1$ the regions are disks. The interior range is always nonconvex. **Corollary 7.2** gives an exact example. For five unit numbers summing to $1/2$, the real value $657/200$ passes every affine-modulus test yet cannot occur as the sum of squares.

The unitary matrix test in Section 8 is unconditional. The application to block Hecke eigenvalues is a necessary test under the explicit unit-modulus hypothesis, with no claim of global realization. Arthur Bik, Adam Czapliński and Markus Wageringel study the [related orthogonal problem](https://arxiv.org/abs/1905.05983).

[First edition](https://github.com/DevSingh05/math/tree/ce78478408cf2cabf89a3ac3e43c025e110d2952/circular-slices) · [Version history](https://devsingh05.github.io/math/results/circular-slices/#history)

## Earlier results

For complex monic polynomials subject to $k$ complex affine coefficient equations, Theorem 1.1 gives at most $k$ interior roots with multiplicity and $2k+1$ distinct boundary roots at any locally extreme point in a closed disk or its closed exterior. Both counts are attained together in a disk. In the slice fixing the first $k$ coefficients, Theorem 2.3 shows these two counts characterize exposedness and local extremality even when boundary roots repeat. The proof uses a coefficient contraction from [Robinson’s energy delay theorem](https://doi.org/10.1016/j.trmi.2016.12.004). Theorem 3.1 gives a simultaneous coincidence result, with no claim that the coincidence counts are optimal.

For odd $n=k+1$ at least five, Theorem 4.1 maximizes the modulus of the second elementary symmetric function and of the sum of squares on a sample of unit complex numbers with prescribed sum of length below one. The extremal configurations separate at a root of a cubic. Theorem 5.1 gives the exact selection rule for a family containing both problems. The five-point configuration with zero sum appears in [MichaelT's question](https://mathoverflow.net/q/480824).

## Reproduction

The proofs in the paper are analytic. The supplementary checks concern the moment formulas.

- Run `python3 -B Moments.py` with SymPy 1.14.0 to expand the identities and compare rational samples using exact arithmetic. The finite tests do not prove the inequalities over the circle.
- Run `lake env lean -DwarningAsError=true /absolute/path/to/Transition.lean` in a Mathlib checkout at `b19a33db3379b26e9dd8e640ee93c4f0548fca0a` with Lean 4.37.0. This checks the two endpoint slope identities, monotonicity of the cubic on the relevant interval and the squared elementary value at the lower endpoint. The root geometry, second variation and maximization are outside the formalization.
- Run `python3 -B Region.py` for the crossing identities and the strict gap. Compile `Fiber.lean` with the same Lean command and Mathlib revision as above. It verifies the polynomial elimination, the numerator sign in the derivative and the numerical strict separation. The global image proof is on paper.
- Compile the paper with three passes of `pdflatex -no-shell-escape -halt-on-error Circle.tex` in a fresh copy. Run `shasum -a 256 -c SHA256SUMS` against the distributed files before recompiling.

The manuscript and exposition are licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
