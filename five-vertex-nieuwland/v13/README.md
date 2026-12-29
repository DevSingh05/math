# The five-vertex minimum is attained

How much can a convex solid grow and still slide through a straight tunnel in the original? The two copies can start in different orientations. The moving copy keeps its orientation during the slide. The supremum of scales with positive clearance is the Nieuwland number $\nu(K)$.

**Some solid with five extreme vertices attains the minimum $m$.** The [new uniform theorem](Lean/Broad13Boost.lean) gives strict passage at $1+10^{-24}$ for every full-dimensional hull of five points. Together with the earlier example at the tetrahedron value, this gives

$$
1+10^{-24}<m\le 2\sqrt3-\sqrt6.
$$

The guaranteed excess over one has grown by a factor of **10,000** since [version 12](https://devsingh05.github.io/math/results/five-vertex-nieuwland/#rev-125631ed8670). [Bence Hervay](https://bence.io/research/first-hypernopert-and-sub-projects/#the-lowest-nieuwland-numbers-with-4-5-and-6-vertices) evaluated the proposed minimizer, a triangular bipyramid, at $s\approx1.00722382534237$. **The comparison with every five-vertex solid remains open.**

[Illustrated summary (PDF)](https://devsingh05.github.io/math/five-vertex-nieuwland/v13/Global-five.pdf) · [Proof bundle (ZIP)](https://devsingh05.github.io/math/five-vertex-nieuwland/v13/Proof.zip) · [Current Lean results](Lean/Passage13.lean)

## Correction to the earlier grid reports

**I withdraw the coverage and remainder counts from the second sweep in version 11 and the version 12 search that used its output.** The earlier first sweep of version 11 left 138,947,734 boxes. That is the point from which the corrected search starts.

The error was in an external program bounding a linear function on the moving copy. Normalize the endpoints of a diameter to $(0,0,0)$ and $(1,0,0)$ and write the third point as $(a,h,0)$. In direction $(x,y,z)$ its contribution is $xa+yh$. The program omitted $xa$. An underestimate can make an invalid placement appear to fit. In [one explicit example](Lean/Correction13.lean), the incomplete rule accepts an orientation that fails even at scale one for every translation. Lean verifies a different placement for the same five-vertex input at $1.00722384$.

I rechecked the recorded orientations using all three coordinates of every moving point. For the triangle tests the audit gives the following counts.

| External test | Rechecked | Failed |
| --- | ---: | ---: |
| Version 11, second sweep | 55,206,950 | 41,610,626 |
| Version 12, quarters | 771,371,157 | 642,198,296 |
| Version 12, eighths | 702,096,385 | 599,432,880 |

The corrected rule accepted 13,596,324 tests from version 11, 129,172,861 quarter tests and 102,663,505 eighth tests. In version 12, 1,241,631,176 of 1,473,467,542 recorded triangle tests failed. A failed test means the proposed certificate did not justify dropping that box. Another orientation or a finer partition may succeed. These counts refer to tests, whose boxes differ in size. The corrected test cannot recover regions omitted earlier in the traversal.

The error does **not** affect the [version 12 uniform bound](Lean/Uniform12.lean), the [real regions proved in Lean](Lean/Bulk12.lean) or the [128 earlier box proofs](Lean/Twin11.lean). Their statements and proofs do not rely on the removed counts. Historical releases retain their original wording. This correction supersedes their affected numerical claims.

## A width bound in every direction

Normalize the diameter to one. Choose the point farthest from its line, at distance $h$. The projection onto the plane of those three points contains a triangle of base one and height $h$.

Suppose a slab of thickness $kh$ contains the solid. Its normal can point **in any direction**. Use that normal as the vertical coordinate of the moving shadow. Its span is at most $kh$. A horizontal coordinate perpendicular to both the normal and the diameter has span at most $2h$.

A second choice is to project the points onto the plane perpendicular to the slab normal, [normalize a longest projected chord](Lean/Broad13Width.lean) and apply the earlier [five-direction estimate](Lean/Shape12Width.lean). The projected diameter is at most one. Undoing the normalization therefore gives a [horizontal span](Lean/Broad13Frame.lean) of at most $0.9510566$.

A rectangle of height $\alpha h$ and width $1-\alpha$ fits in the original triangle for $0\le\alpha\le1$. Choosing the smaller horizontal span yields the [all-direction inequality](Lean/Broad13Slab.lean)

$$
\nu(K)\ge \frac{1}{\min(2h,0.9510566)+k}.
$$

If $\nu(K)<1.0073$, the earlier [thickness estimate](Lean/Shape12Slab.lean) gives $h>1/113$. Substituting in the inequality shows that **every directional span exceeds $0.0086$**. For $h\le0.3$, one checks the endpoints of the concave quadratic $h(1-2.0146h)$. For larger $h$ the second span bound suffices.

## One center with many sets of weights

Choose an affine dependence among the five points $P_i$ with coefficients $r_i$ satisfying

$$
\sum_i r_i=0,\qquad \sum_i r_iP_i=0,\qquad \sum_i |r_i|=1.
$$

Each $|r_i|\le1/2$. Take a center with weights $b_i=(1-|r_i|)/4$. Given any supporting plane, choose a furthest point $P_j$. The weights $b_i+\varepsilon r_i/4$ represent the same center for either sign $\varepsilon$. They stay nonnegative. Pick the sign giving $P_j$ weight $1/4$.

The center is therefore at least a quarter of the directional span from each supporting plane. This proves [the ball of radius $1/468$](Lean/Broad13Flex.lean). A second estimate applies to a prescribed center. If each weight is at least $117d$ for $d>0$, then $117\cdot0.0086>1$ gives a [ball of radius $d$](Lean/Broad13Ball.lean).

## A larger affine step

For three or four coplanar active points there are at most six connecting segments. Suppose the other points can move at most $1.01$ along a common transverse direction to centers of balls of radius $\delta$ in the hull. For $0<\delta\le1/500$, [seven adjustments](Lean/Broad13Axes.lean) suffice. Each segment can rule out at most one of them. The [chord selection](Lean/Broad13Choose.lean) and [affine map](Lean/Broad13Map.lean) use the surviving direction.

The new step coefficient is $0.49$. The [signed energy estimate](Lean/Broad13Energy.lean) writes the remainder as a sum of squares with nonnegative coefficients. This [expansion on a plane](Lean/Broad13Pass.lean) gives the [passage bound](Lean/Broad13Gain.lean)

$$
\nu(K)>1+\frac{\delta^2}{615}.
$$

A first choice of weights gives [strict passage at $1+10^{-25}$](Lean/Broad13Uniform.lean). The [stronger argument](Lean/Broad13Stronger.lean) uses the threshold $\rho=16/10^{10}$ and two choices of center.

- **Every $|r_i|\ge\rho$.** Choose the sign so two coefficients are positive. The segment joining their vertices crosses the opposite triangle at $O$. Move $O$ one percent toward the midpoint of the segment. Give each endpoint weight $0.005$ and each triangle vertex weight $1.98|r_i|$. The center stays on the same line, and all weights are at least $1.98\rho$. Use $\delta=1.98\rho/117$.
- **Some $|r_i|<\rho$.** Another coefficient has magnitude at least $0.2499$. Flatten one point into the plane of three others. At least $0.99/468$ of radius remains, so take $\delta=1/500$. The transfer back costs a factor of at most $1+4.02\rho$.

The [two inequalities](Lean/Broad13Pivot.lean) both give the guaranteed excess $10^{-24}$, independently of the grid.

## Four continuous parameters for the two views

For a fixed solid, choose its two projection planes. A [closed unit disk](Lean/Disk13.lean) describes each plane using an upper-hemisphere normal

$$
(x,y,\sqrt{1-x^2-y^2}).
$$

Once the planes are fixed, [two relative signs](Lean/Pair13.lean) account for handedness. Let $H_i$ be the host points and $Q_j$ the moving points after selecting the sign. The remaining scale, planar rotation and translation can be combined in the map

$$
(X,Y)\longmapsto (pX+qY+u,\ pY-qX+v).
$$

Its squared scale is $p^2+q^2$. For each ordered host pair take a perpendicular $n$ to its difference. For each moving vertex the transformed point must have scalar product with $n$ at most $\max_i n\cdot H_i$. The [polygon test](Lean/Panel13.lean) shows that these inequalities suffice even when some projected points coincide or are collinear.

For five vertices the formula produces at most 125 rows, including repetitions and zero rows. The [feasible set](Lean/Sim13.lean) in $(p,q,u,v)$ is a bounded polytope. From any feasible point the [active-constraint argument](Lean/Vertex13.lean) can reach a vertex without decreasing squared scale. At that vertex [four independent tight rows](Lean/FourContacts.lean) determine all four unknowns. The four contacts need not involve four different moving vertices. Solve the nonsingular systems and check each answer against every row.

The [exact criterion](Lean/AllViews13.lean) states that $\nu(K)>s$ for $s>0$ precisely when some two disk points, relative sign and valid four-row choice give squared scale greater than $s^2$. The [compactness proof](Lean/ContactLimit13.lean) shows that a placement with boundary contact exists at the supremum. So for every $s>0$ the [weak comparison](Lean/Optimal13.lean) $\nu(K)\ge s$ also reduces to one pair of disk points, one sign and one valid four-row choice, with squared scale at least $s^2$. This includes the exact proposed scale itself.

This reduces the search over placements for one solid to four continuous coordinates and finite choices. The two disks still range continuously, and the shapes in the conjecture also vary. For earlier work on planar similarity and polygon containment see [Timothy M. Chan and Isaac M. Hair, SoCG 2024](https://doi.org/10.4230/LIPIcs.SoCG.2024.34).

## Independent pole heights

Take an equilateral triangle of circumradius one. Place the two poles on its central perpendicular on opposite sides at heights $h,b>0$. [The comparison for this family](Lean/Shape13All.lean) allows the heights to vary independently. It gives $\nu\ge s$ at Hervay’s proposed value for the entire positive quadrant and shows that equality requires similarity to the proposed bipyramid. The [height ranges](Lean/Shape13Range.lean) and [certified subdivisions](Lean/Shape13Join.lean) meet without a gap. Identifying the value at the candidate also uses [Hervay’s separate upper certificate](https://github.com/bence-hervay/nopert-nieuwland-lean/blob/6e5b9fbf5f24845b10e50ae981332e99f04acc06/Polyhedra/Other/LowestNuTriangularBipyramid/Result.lean). Solids with an arbitrary equator or displaced poles still require a global argument.

After interchanging poles if needed, let $h\le b$. A projection along an edge makes one equatorial point coincide with the lower pole. A small rotation uses the extra height of the taller pole. The proof checks 105 polynomial coefficients, uses 1,042 exact camera certificates in thirteen regions and handles $b\ge15$ by fitting a rectangle into a triangle. For example, $1\le h\le1.25$ and $h+0.01\le b\le1.26$ give $\nu\ge1.0073$.

## Replacement search

The corrected search starts from all **138,947,734 boxes** left by the first version 11 sweep. It checks all coordinates of each moving vertex. The independent integer replay removed **57.98285%** of those input tuples and closed 32,911,345 whole parent boxes.

| Disposition | Share of incoming tuples |
| --- | ---: |
| Projection certificates | 57.35307% |
| Geometric exclusions | 0.62952% |
| Thin regions | 0.00026% |
| Still open | 42.01715% |

Subdivision and merging left **708,531,160 rectangles** containing **0.08610556%** of the original raw lattice. A single parent can leave several smaller rectangles. This grid contains geometrically impossible tuples. Its retained share gives no estimate of the fraction of the proof left.

A [two-apex test](Lean/Sweep13.lean) permits a three-dimensional moving frame. The [sixty sample regions](Lean/Sweep13Samples.lean) have separate Lean proofs on continuous boxes. The large search counts require external integer verification. A complete global certificate is still missing.

## Earlier results and versions

The [attainment proof](Lean/GlobalFive.lean) excludes collapse to a line, flattening and loss of a vertex. The [tetrahedron comparison](https://devsingh05.github.io/math/results/tetrahedron-nieuwland/) and a [shallow cap](Lean/CapFamily.lean) supply the upper bound. Every [square-base pyramid](Lean/SlantAll.lean) has passage number at least $1.00723$.

The [rational covering criterion](Lean/RationalCover.lean) gives a finite certificate formulation for the sharp bound with rigidity. Later proofs allow [varying rotations](Lean/MovingSpin.lean), [moving sight lines](Lean/SheetSound.lean) and [all rolls for a triangular opening](Lean/RollGeometry.lean). The [version 12 geometric results](Lean/Passage12.lean) include [displaced poles](Lean/Ana12Near.lean). The revision history on [entry 74](https://devsingh05.github.io/math/results/five-vertex-nieuwland/) retains the dated releases and their archived proof downloads.

## Reproducing the proof

Download the [proof bundle](https://devsingh05.github.io/math/five-vertex-nieuwland/v13/Proof.zip) and follow the instructions in `Lean/README.md`. The [entry point](Lean/Passage13.lean) brings together 978 project modules. See the [verification record](Verification.txt), [axiom audit](Audit/Lean.txt) and [kernel replay](Audit/Replay.txt). The proof of the uniform bound is independent of the numerical searches. For the external replays, the audit guide explains how to supply inputs from versions 10, 11 and 12. The two withdrawn decision streams are used only to reproduce the correction. No journal peer review is recorded.

The proof uses Bence Hervay’s definitions and exact contact data, and the qualitative passage theorem of [Tom Murphy VII and the Noperts contributors](https://github.com/tom7/noperts/blob/df575cc1ba80616d9adc09bfce7f7c2aaedfc0c6/proof/Minimality/FewVertices.lean). The archive gives the full source credits and license texts. [Related work](Prior-work.md) · [Checksums](SHA256SUMS)
