# The perimeter, diameter and inradius diagram for planar convex bodies

Dev Pratap Singh · Second edition · 28 December 2026

[Paper](Perimeter.pdf) · [LaTeX](Perimeter.tex) · [First edition](https://github.com/DevSingh05/math/tree/b5c5e3573fabcd653da00737233089b3c06f4df0/perimeter-diagram)

Theorem 1.1 gives both boundaries of the planar perimeter diagram, every equality case and all intermediate values. The new Sections 7 and 8 use it to study what remains after moving all supporting lines inward by the same distance.

## Which maximizer survives?

Keep diameter one. Write $t=1/2-q$ for the depth, $R=1/2+q(1-2r)$ for the prescribed circumradius, and $N$ for the largest possible perimeter at that depth. The parameter $r$ bounds the inradius of the inner body after dividing lengths by $2q$.

For fixed $0<r<r_c$, put $a=\sqrt{1-2r}$ and $p=\sqrt{(1-2r)/(1+2r)}$. The first transition of the diameter and inradius diagram lies at $0.263555<r_c<0.263556$. Its first branch is the slice perimeter $S(r)=2\arcsin(2r)+2\sqrt{1-4r^2}$.

The first edition bounded the normalized deficit by a constant times $\sqrt q$. Theorem 7.1 determines its strictly positive leading coefficient as $q$ tends to zero.

$$
S(r)-\frac{N}{2q}=4pa(2a-1)\sqrt q+O_r(q).
$$

Many different shapes attain the limiting perimeter. The correction selects one. In suitable coordinates take the unit disks with centers $(-a,r)$ and $(1-a,r)$ and keep their intersection in the strip $|y|\le r$. Its top and bottom edges have different lengths.

- Corollary 7.2 gives an error of order at most $\sqrt q$ in Hausdorff distance for normalized inner bodies when the unscaled perimeter deficit from the true optimum is $O(q^2)$.
- Corollary 7.3 forces a scalene triangle for every balancing triple of circumcontacts of every perimeter maximizer in this regime. By the [inner area classification](https://devsingh05.github.io/math/results/sharp-inner-area/) the two objectives cannot share a maximizing body there.
- Theorem 8.1 proves a unique transition near $r_c$ for sufficiently small positive $q$. It determines the leading displacement to the left and gives coexistence of two different types of maximizer at the transition. This is a local result. The full inner-perimeter problem at arbitrary depth remains open.

## Verification

The standard-library integer comparisons from the first edition are unchanged. Run with Python 3.10 or later and assertions enabled.

    python3 Short.py
    python3 Lower.py

[Short.py](Short.py) checks 1,284 terminal boxes. [Lower.py](Lower.py) checks the switch and five intervals with 74, 247, 634, 2,814 and 2,814 terminal rectangles. The first edition describes the independent interval reproduction.

[Variance.lean](Variance.lean) checks the three-point variance, projection bound and equality implication. [Selection.lean](Selection.lean) verifies the sign estimate for the second derivative in Section 7 and the algebra of the half-base and slope comparisons in Section 8, assuming the differentiated radius equation for the slope. It does not formalize the geometry, the finite comparisons, convergence or uniqueness of the transition.

Using Lean 4.37.0 from [the tested Mathlib checkout](https://github.com/leanprover-community/mathlib4/tree/b19a33db3379b26e9dd8e640ee93c4f0548fca0a), supply the local paths to these files.

    lake env lean -DwarningAsError=true /path/to/Variance.lean
    lake env lean -DwarningAsError=true /path/to/Selection.lean

Separate AI reviews examined the mathematics and priority. No journal peer review is recorded.

[File checksums](SHA256SUMS) · [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)
