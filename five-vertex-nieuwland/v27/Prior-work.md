# Prior work and scope

Review date 28 December 2026. Searches covered the original statements and proof repositories, arXiv abstracts and full text, mathematical reference entries, GitHub and Hexagon. I used variants of “five vertices”, “triangular bipyramid”, “minimum Nieuwland number”, “uniform enlargement”, “capped tetrahedron”, “oblique square pyramid”, “generic perturbation”, and the numerical candidate. I did not locate an earlier proof of the full five-vertex comparison or the exact capped interval in the material checked. Search coverage and indexing are incomplete.

## What is already established

- [Bence Hervay’s statement of the problem](https://bence.io/research/first-hypernopert-and-sub-projects/#the-lowest-nieuwland-numbers-with-4-5-and-6-vertices) distinguishes the evaluated solid from the minimization over all shapes. His [fixed-solid proof](https://github.com/bence-hervay/nopert-nieuwland-lean/blob/6e5b9fbf5f24845b10e50ae981332e99f04acc06/Polyhedra/Other/LowestNuTriangularBipyramid/Result.lean) is the source of the target. The [explorer](https://bence.io/nieuwland-explorer/constraints/lowest-nu-triangular-bipyramid) documents the two limiting poses. The present work uses his height parameter and exact pose data.
- [Tom Murphy VII and contributors](https://github.com/tom7/noperts/blob/df575cc1ba80616d9adc09bfce7f7c2aaedfc0c6/proof/Minimality/FewVertices.lean) establish Rupertness for full-dimensional hulls of at most five points. Their result supplies the pointwise input for the uniform theorem in the inherited project. Their [minimality account](https://github.com/tom7/noperts/blob/df575cc1ba80616d9adc09bfce7f7c2aaedfc0c6/minimality.md) also describes the six-point case.
- [Dev Pratap Singh’s tetrahedron paper, v3](https://devsingh05.github.io/math/results/tetrahedron-nieuwland/#rev-0737de5419be) gives the sharp four-vertex stability inequality. The five-point comparison reuses the tetrahedral obstruction and the near-degenerate and close-to-candidate results in the previous Passage project.

## Nearby methods

Jakob Steininger and Sergey Yurkevich developed [an algorithmic approach to the Rupert problem](https://arxiv.org/abs/2112.13754). Albin Fredriksson investigated [nonlinear optimization for the Rupert property](https://arxiv.org/abs/2210.00601). Raj Gosain and Benjamin Grimmer studied [highly optimized polyhedral passages](https://arxiv.org/abs/2509.08190), including the regular tetrahedron pose used here. Kavin Satheeskumar and Liam Benoit studied [quadratic feasibility and polar duality](https://arxiv.org/abs/2608.14912). General projection search, nonlinear optimization, finite covering and the regular pose are established tools.

## What this project adds to its previous version

The main additions are the compact attainment proof for five genuinely extreme vertices, the matching obstruction and passage for an inclusion interval around the regular tetrahedron, the complete square-base family at arbitrary slant, a larger local certificate, and the reduction of the original comparison to growing blocks of generic integer data. The specific thresholds, proof files and tests are recorded in the archive. No claim of first discovery follows from these searches.

## Version 12

The sharp five-vertex comparison is still described as a numerical conjecture in [Hervay’s account](https://bence.io/research/first-hypernopert-and-sub-projects/#the-lowest-nieuwland-numbers-with-4-5-and-6-vertices). The uniform excess proved in this edition is much smaller than the proposed sharp excess.

The width of polygons of diameter one was studied by A. Bezdek and F. Fodor in *On convex polygons of maximal width*, Archiv der Mathematik 74 (2000), pp. 75–80. See also [Bingane’s discussion](https://arxiv.org/pdf/2010.02490). The five-direction certificate here uses a designated diameter, rational data and a finite support-change argument. The oblique construction develops the earlier planar waist idea into a quantitative bound via the signed energy estimate and the two cases for affine coefficients.

## Version 13

For related planar optimization see [Timothy M. Chan and Isaac M. Hair, Convex Polygon Containment, SoCG 2024](https://doi.org/10.4230/LIPIcs.SoCG.2024.34). The version 13 formal argument treats five projected points, including degeneracies, and composes the finite linear test with the two three-dimensional choices of plane. The older aggregate results for the second version 11 sweep and the dependent version 12 sweep are withdrawn. This edition starts the replacement before the affected decisions.

## Version 14

The new analytic comparisons use the straight-line passage definition and the equatorial model from the preceding editions. The projection search builds on the fixed-shape reduction of version 13. Its four-row method and its elimination of translations by balanced triples are described in the accompanying proof archive. The fixed-plane obstruction concerns variation of the solid while keeping its two projection planes fixed. It places no upper bound on the optimum over all choices of planes.

## Version 15

The pole choice uses the classical affine-dependence argument for Radon’s theorem. In three dimensions, five extreme points admit a partition into a pair and a triple with intersecting convex hulls. A zero coefficient is allowed. The [equatorial reduction](Lean/Radon15Chart.lean) combines this argument with relabeling and the earlier passage invariance proofs. The normal-coordinate estimates and the projection experiments build on the two-view test in version 13. See [Bence Hervay’s formulation and fixed-solid results](https://bence.io/research/first-hypernopert-and-sub-projects/#the-lowest-nieuwland-numbers-with-4-5-and-6-vertices) for the distinction between evaluating the candidate and proving global minimality.

## Version 16

This edition uses the preceding equatorial normalization, the pole-line projection and the four-constraint argument for planar similarity. For a triangular opening the active constraints imply an alignment with a side. See [the planar contact argument](Lean/Tri16Tie.lean). The [grid proof](Lean/Grid16.lean) works in new product coordinates. For the original conjecture and the reference value see [Bence Hervay’s discussion](https://bence.io/research/first-hypernopert-and-sub-projects/#the-lowest-nieuwland-numbers-with-4-5-and-6-vertices).

## Version 17

This edition combines a direct coordinate estimate for the earlier nine-distance theorem with a larger closed region for a version 16 camera. The original shape and its contact scale are unchanged. The numerical stress tests are independent of the proof of the tolerance increase.

## Version 18

The new triangle and two-segment criteria build on the pole-line projection and the product chart. The permutation argument uses the earlier affine frame implication in [SwivelExpansion](Lean/SwivelExpansion.lean) and the classical rearrangement inequality for matching three side lengths. [Gram18Order](Lean/Gram18Order.lean) applies the library inequality to the determinant gain. The [new restriction](Lean/Add18.lean) on the moving view concerns the original straight-line comparison. See [Hervay’s account](https://bence.io/research/first-hypernopert-and-sub-projects/#the-lowest-nieuwland-numbers-with-4-5-and-6-vertices) for the proposed value and its evaluation on the candidate.

## Version 19

The fixed moving direction is inherited from the prior pole-line construction. The three-point criterion uses the earlier affine frame theorem and the planar distance comparisons. The [three-chord argument](Lean/Lift19Chords.lean) allows the targets to range over the entire solid before reducing their possible locations. The [version 18 obstruction](Lean/Add18.lean) explains why other moving projections are still needed. See [Bence Hervay’s formulation](https://bence.io/research/first-hypernopert-and-sub-projects/#the-lowest-nieuwland-numbers-with-4-5-and-6-vertices) for the proposed minimum and the evaluation on the fixed example.

## Version 20

The reference remains [Bence Hervay’s proposed five-vertex minimum](https://bence.io/research/first-hypernopert-and-sub-projects/#the-lowest-nieuwland-numbers-with-4-5-and-6-vertices). The lifting argument starts from the [two-view formulation](Lean/FiveBase.lean), the [attained limiting fit](Lean/ContactLimit13.lean) and the [earlier affine criterion](Lean/SwivelExpansion.lean). The planar support reduction uses Carathéodory’s theorem as formalized in mathlib. The [weighted support argument](Lean/Thin20.lean) adds a linear objective to keep the recovered direction nonzero. The [previous three-point comparison](Lean/Lift19Chords.lean) supplies the moving projection along the poles used in the new grid searches.

## Version 21

The target is [Bence Hervay’s five-vertex comparison](https://bence.io/research/first-hypernopert-and-sub-projects/#the-lowest-nieuwland-numbers-with-4-5-and-6-vertices). The [previous lifting result](Lean/Passage20.lean) gives separated lifts below the passage number. The new [support calculation](Lean/Support21.lean) and [six boundary tests](Lean/Uniform21.lean) concern a fixed moving frame and the equatorial opening. The [altitude bound](Lean/Chord15Altitude.lean) and [necessary central separation](Lean/Axis20.lean) are used in [the obstruction](Lean/Barrier21.lean). The grid also uses [the earlier interpolation theorem for three targets](Lean/Bulk20.lean).

## Version 22

The comparison is [Bence Hervay’s numerical conjecture](https://bence.io/research/first-hypernopert-and-sub-projects/#the-lowest-nieuwland-numbers-with-4-5-and-6-vertices). The ten-triple test applies Helly’s theorem in dimension two, using its formalization in mathlib. The [quadrilateral argument](Lean/Diamond22.lean) uses a crossing in a projected polygon. [Its metric step](Lean/Panel22.lean) uses the earlier [lifting criterion](Lean/Lift19.lean). The chamber estimates build on the [previous local comparison](Lean/Axis20Radius.lean) and [version 20 tilt argument](Lean/Axis20.lean). No claim of priority for a general convexity principle is intended.

## Version 23

[Bence Hervay’s comparison](https://bence.io/research/first-hypernopert-and-sub-projects/#the-lowest-nieuwland-numbers-with-4-5-and-6-vertices) gives the reference shape and contact value. The [pentagon in version 22](Lean/Pentagon22.lean) is the example used for the [new comparison of opening sizes](Lean/Gap23.lean). The [translation inequalities](Lean/Opening23.lean) use the earlier support calculation, and [interpolation](Lean/Box23.lean) uses the [version 21 bound](Lean/Curve21.lean). The [full polygon formulation](Lean/Full23.lean) uses barycentric coordinates and the earlier separating-line characterization. The unrestricted comparison at the conjectured scale remains open.

## Version 24

[Bence Hervay](https://bence.io/research/first-hypernopert-and-sub-projects/#the-lowest-nieuwland-numbers-with-4-5-and-6-vertices) gives the proposed extremal triangular bipyramid and its fixed-solid value. The [placement formulation](Lean/Free23.lean) and [full host](Lean/Full23.lean) come from version 23. Version 24 uses standard convexity, support functions and Fourier–Motzkin elimination. The [sharp fraction](Lean/In24.lean), [fixed-scale obstruction](Lean/Surplus24.lean) and [minimum spread test](Lean/Range24.lean) concern restricted placement in a pair of views. The [oblique triangle search](Lean/Bands24.lean) builds on the [folding argument](Lean/Height22.lean) and [metric certificate](Lean/Metric22.lean). The full minimum conjecture remains open.

## Version 25

The sample in the [previous proof bundle](https://github.com/DevSingh05/math/blob/c207db84f2d144035b4a7e066591f671d10ac3a0/five-vertex-nieuwland/v24/Proof.zip) and [fixed-view formulation](Lean/Mass24Lift.lean) come from version 24. The proof uses the earlier [square clearance estimate](Lean/Guard.lean) and [finite projection of inequalities](Lean/Eliminate24.lean). The [new obstruction](Lean/BufferedGap.lean) applies throughout a box in the same fixed frames as the positive result. No upper bound on the unrestricted Nieuwland number follows from that obstruction.

## Version 26

[Bence Hervay](https://bence.io/research/first-hypernopert-and-sub-projects/#the-lowest-nieuwland-numbers-with-4-5-and-6-vertices) established the comparison value for the reference solid. The unrestricted conjecture is open. This version applies barycentric interpolation to quadratic area tests and polynomial sign checks to moving quaternions. The [prism result](Lean/Prism26.lean) builds on [the planar sign criterion](Lean/PlaneSigns.lean), [quaternion frames](Lean/CamFrame.lean) and [perturbation estimates](Lean/Perturb5.lean). The [height proof](Lean/Center26.lean) uses the earlier affine enclosures and stability estimate. The [band proof](Lean/Bands26.lean) builds on the [oblique targets](Lean/Offset24.lean).

## Version 27

The [three-piece test](Lean/Prism27.lean) combines the earlier [simplex partition](Lean/Prism26Domain.lean), [swept openings](Lean/Opening23.lean) and [active-coordinate correction](Lean/Box23.lean). The [barycenter counterexample](Lean/Need27.lean) explains why a fixed opening matters. [The new central proof](Lean/Center27.lean) uses the earlier adaptive comparisons around the proposed minimizer. The general minimum conjecture remains open.
