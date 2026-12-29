# The five-vertex minimum is attained

How much can a convex solid grow and still slide through a straight tunnel in the original? The two copies can start in different orientations. The moving copy keeps its orientation during the slide. The supremum of scales with positive clearance is the Nieuwland number $\nu(K)$.

**Some solid with five extreme vertices attains the minimum $m$.** The [uniform theorem](Lean/Broad13Boost.lean) gives strict passage at $1+10^{-24}$ for every full-dimensional hull of five points. Together with the earlier example at the tetrahedron value, this gives

$$
1+10^{-24}<m\le 2\sqrt3-\sqrt6.
$$

The [version 13](https://devsingh05.github.io/math/results/five-vertex-nieuwland/#rev-cb26a6db3e2d) guarantee for all shapes is unchanged. [Bence Hervay](https://bence.io/research/first-hypernopert-and-sub-projects/#the-lowest-nieuwland-numbers-with-4-5-and-6-vertices) evaluated the proposed minimizer, a triangular bipyramid, at $s\approx1.00722382534237$. **The comparison with every five-vertex solid remains open.**

[Illustrated summary (PDF)](https://devsingh05.github.io/math/five-vertex-nieuwland/v14/Global-five.pdf) · [Proof bundle (ZIP)](https://devsingh05.github.io/math/five-vertex-nieuwland/v14/Proof.zip) · [Current Lean results](Lean/Passage14.lean)

**Version 14.** The proposed bound now holds when all five vertices of a centered equilateral bipyramid move independently by a small common tolerance. The tolerance works for any two positive pole heights. In a narrower height range the poles can each move sideways by **18% of the equatorial circumradius**, in unrelated directions. For any equatorial triangle, one pole at least 3.1 times the longest side suffices if both feet lie in the triangle. A separate result handles thin scalene triangles with a common pole foot at all heights.

## Moving all five vertices

The [centered family in version 13](Lean/Shape13All.lean) has an equilateral triangle of circumradius one and two poles on the perpendicular through its center. Write the vertices as

$$
 (-\sqrt3/2,-1/2,0),\quad (\sqrt3/2,-1/2,0),\quad (0,1,0),
$$

$$
 (0,0,-h),\qquad (0,0,b),\qquad h,b>0.
$$

Now move each vertex independently by Euclidean distance at most **0.000000076**. The triangle may become scalene and the poles may move off the axis in different directions. For every resulting full-dimensional hull $Q$, [Lean proves](Lean/Tube14.lean) that $\nu(Q)\ge s$. Equality requires $Q$ to be similar to Hervay’s candidate.

Here $s$ denotes the exact contact scale. There is no bound on the ratio of the reference heights. The tolerance is measured in units of the original equatorial circumradius.

Relabel the reference poles so $h\le b$. The [transfer proof](Lean/Tube14Transfer.lean) gives larger tolerances in several ranges. Each row gives a sufficient condition, so when rows overlap the larger applicable tolerance may be used.

| Reference heights | Distance allowed per vertex |
| --- | ---: |
| All $0<h\le b$ | 0.000000076 |
| $h+b\le0.17$ | 0.00001 |
| $1.11727\le h\le1.11773$ and $b-h\le0.0001$ | 0.00001 |
| $h\ge1.11773$ | 0.00000019 |
| $h\ge1.13$ | 0.0000165 |
| $b\ge1.26$ | 0.0000125 |
| $b\ge1.5$ | 0.00004 |
| $b\ge3$ | 0.00014 |

### How the clearance is preserved

Suppose the reference hull contains a ball of radius $r$ centered at $z$. If every vertex moves by less than $tr$ with $0<t<1$, [the perturbed hull](Lean/Perturb5.lean) lies between copies of the original scaled about $z$ by $1-t$ and $1+t$. To preserve strict passage at $s$, a sufficient lower bound for the reference passage number is any number greater than $s(1+t)/(1-t)$.

The proof combines [interior balls](Lean/Tube14Ball.lean) with [bounds adapted to the height range](Lean/Tube14Rates.lean). Across the bounded ranges, 1,093 [camera certificates](Lean/Tube14Board.lean) supply [the needed reference estimates](Lean/Tube14Profile.lean). For very small total height, a [direct projected rectangle](Lean/Tube14Flat.lean) works even after the movements. Close to the proposed minimizer, there need not be spare clearance in the reference shape. A [direct comparison of squared distances](Lean/Tube14Center.lean) gives the larger tolerance in the central range and preserves the equality condition.

## Two poles free to move sideways

Keep the equatorial triangle exactly equilateral with circumradius one. Write the poles as $(x,y,-h)$ and $(u,v,b)$, and let

$$
 a=\max\{\sqrt{x^2+y^2},\sqrt{u^2+v^2}\}.
$$

For **every pair of lateral displacements with $a\le0.18$**, [the proposed bound and equality condition hold](Lean/Offset14.lean) when both heights lie independently in $[1.117609,1.117614]$. The four lateral coordinates have no alignment requirement.

The same conclusion holds for $1.095\le h,b\le1.1177$ when $|h-b|\le0.04a$. A further case covers heights in $[1.11759,1.11763]$ with difference at most $0.0000056$. In the range with $|h-b|\le0.04a$ and $0.00002\le a\le0.18$, the passage number stays strictly above $s$ after [independent additional movements](Lean/Offset14Stable.lean) of up to $0.0000000017$ per vertex.

### Collapsing an edge in the moving shadow

Use the pole with the larger displacement first. By symmetries of the equatorial triangle it can be written $(X,-Y,-h)$ with $X\ge0$ and $Y\ge a/2$. Put $W=\sqrt{h^2+(1+Y)^2}$. Before normalization, use the rows

$$
 \left(0,\frac hW,-\frac{1+Y}W\right),
 \qquad
 \pm\left(1,\frac{X(1+Y)}{W^2},\frac{Xh}{W^2}\right).
$$

Both rows annihilate the difference between the first pole and $(0,1,0)$. The first row has unit length, and the perpendicular second row has length at least one. A [choice among three host directions](Lean/Offset14Host.lean) controls the pole positions in the opening. The proof [bounds the other projected points](Lean/Offset14Margins.lean) and [normalizes the second row](Lean/Offset14Chart.lean) by shortening the image toward a segment in the host shadow.

For an explicit [test of that choice](Lean/Offset14Test.lean), take pole coordinates $(0,-0.05,-1.11761)$ and $(0,0.05,1.117612)$. The first host direction fails for both signs of the displayed moving rows, at every scale at least one and for every translation. Changing the host direction gives a fit at $1.00722384$.

## A scalene triangle with a common pole foot

Change the normalization for this family. Set one equatorial side to length one and take the vertices

$$
 (0,0,0),\quad(1,0,0),\quad(c,H,0),
$$

$$
 (x,y,-u),\qquad(x,y,v).
$$

Assume $H,u,v>0$, $0\le c,x\le1$ and $0\le y\le H$. The common foot $(x,y)$ can be outside the triangle. With no restriction on the ratio of pole heights, the [all-heights estimate](Lean/Scalene14.lean) gives

$$
 \nu\ge\frac{\sqrt{4/5}}{4/5+H}.
$$

For $H\le0.088$ this gives $\nu\ge1.00723$. If $x$ and $y/H$ are in $[1/3,2/3]$ and $u/2\le v\le2u$, then $H\le0.154$ gives $\nu\ge1.0073$.

The [moving projection](Lean/Scalene14Cross.lean) uses a pair of perpendicular segments. The width constant $\sqrt{4/5}$ is [sharp for this two-segment estimate](Lean/Scalene14Sharp.lean). The proof uses [different openings](Lean/Scalene14Host.lean) for short, intermediate and tall poles. The [perturbation result](Lean/Scalene14Stable.lean) allows the two feet to separate. For instance, when $H\le0.088$, moving each of the five vertices independently by up to $0.0000007\min(H,u+v)$ preserves $\nu\ge1.007224$.

## Any equatorial triangle with independent pole feet

Keep the same equatorial coordinates, now choosing a **longest equatorial side** as the unit segment. The poles have heights $u,v>0$ on opposite sides. Their perpendicular feet may lie independently anywhere in the closed triangle, including on its edges. Put $B=\max(u,v)$ and $T=u+v$.

| Sufficient condition | Lower bound for $\nu$ |
| --- | ---: |
| $B\ge3.1$ | 1.0073 |
| $B\ge4$ | 1.03 |
| $u,v\ge3$ | 1.01 |
| $T\le H/8$ | 1.008 |
| $H\le0.10$ and $0.30\le T\le0.70$ | 1.01 |

In the first two rows the shorter pole can be arbitrarily short. Projecting the moving copy onto the equatorial plane gives exactly the triangle. In the host, use the projection onto the plane through the unit edge perpendicular to the equator. The taller pole and the two endpoints give a triangle in this opening. [Take the farther endpoint as origin](Lean/Oblique14Reach.lean) and [turn the moving edge](Lean/Oblique14.lean) parallel to the segment from that origin to the projected pole. For $B\ge3$, this [gives $\nu\ge r$](Lean/Oblique14All.lean) whenever $r\ge1$ and

$$
 r(0.5B+0.8661B^2)\le B^2+0.3365.
$$

For the third row, label the unit edge so $c\le1/2$. [Use both poles](Lean/Pair14Gate.lean) in the host projection. Depending on their positions along the edge, one can [place the moving triangle directly](Lean/Pair14Aperture.lean) or [turn it](Lean/Pair14Turn.lean). [Convexity then includes both feet](Lean/Pair14.lean).

For the last two rows, view the moving copy along the unit edge. Its two perpendicular spans are at most $H$ and $T$. [Fitting the resulting rectangle](Lean/Oblique14Span.lean) into the equator or into the taller pole’s projected triangle gives

$$
 \nu\ge\max\left\{\frac{1}{H+T/H},\frac{1}{T+H/B}\right\}.
$$

### Where the single triangle fails

Take $c=0.5$, $H=0.866$ and poles $(0.42,0.26,-3)$ and $(0.5,0.21,3)$. Use the upper pole’s projected triangle with vertices $(0,0),(1,0),(0.5,3)$. Send the moving point $(x,y,z)$ to

$$
 \frac{(0.5x+3y,\ 3x-0.5y)}{\sqrt{9.25}}.
$$

With this orientation fixed, [optimizing the translation and allowing boundary contact](Lean/Oblique14Sharp.lean) gives the exact maximum scale

$$
 \frac{3\sqrt{9.25}}{9.0775}\approx1.005138397.
$$

This falls below $s$. Using both poles gives $\nu\ge1.01$ for the very same solid.

## Why testing the endpoints can fail

A finite check for each fixed pair of projection planes does not imply that the shapes accepted by those planes form a convex set. Consider the scalene example

$$
 (0,0,0),\quad(1,0,0),\quad(0.51,0.85,0),
$$

$$
 (0.49,0.28,0.65),\qquad(t,0.29,-0.68).
$$

Fix the projection planes given by the host and moving quaternions $(-15,-10,1,2)$ and $(-7,-4,-4,15)$ in scalar-first order. Optimize over **every planar rotation, translation and enlargement** separately for each relative handedness, allowing boundary contact. [Lean verifies the six exact maxima](Lean/Search14Sharp.lean). Their rounded values are

| Last pole coordinate $t$ | Positive sign | Negative sign |
| --- | ---: | ---: |
| [0.49](Lean/Search14Example.lean) | 1.007269474 | 0.995877094 |
| [0.50](Lean/Search14Side50.lean) | 1.003884388 | 1.003812368 |
| [0.51](Lean/Search14Side51.lean) | 0.999501202 | 1.011976477 |

At the two endpoints opposite choices of sign clear the conjectured scale. At the midpoint even the better choice falls below $1.004$. The [nonconvexity result](Lean/Search14All.lean) holds for this fixed pair of planes at every requested scale from $1.004$ through $1.00726$.

**The midpoint itself passes.** A different pair of views covers a [closed eight-dimensional box](Lean/Search14Region.lean) at $1.00722384$. The first two vertices stay fixed. The third vertex’s two horizontal coordinates and the first pole’s three coordinates can each move by $0.002$ in either direction. The final pole satisfies $0.488\le t\le0.512$, and each of its other coordinates can move by $0.002$. Throughout this region the triangle is scalene and both poles are displaced from its circumcenter axis.

### Checking the optimization

For an upper bound, [three supporting inequalities](Lean/Search14Dual.lean) with normals summing to zero eliminate the two translation coordinates. The resulting inequalities restrict the planar rotation and scale. A [finite angular check](Lean/Search14Fan.lean) bounds the maximum squared scale. The [matching placements](Lean/Search14Placement.lean) are [checked in the original views](Lean/Search14Bridge.lean).

Passage tested 7,680 distinct configurations in eight targeted populations, including sheared, unequal-height and obtuse examples. All had strict rational placements at $1.00722384$. In 1,680 follow-up trials, the two handedness choices gave 3,360 optimizations for fixed planes. An independent enumeration of 13,145,374 four-row systems matched every one of those optima. In 243 trials one sign failed at unit scale while the other exceeded the test scale.

These are external checks on selected examples. They give no frequency estimate or extra global coverage. The [version 13 remainder](https://devsingh05.github.io/math/results/five-vertex-nieuwland/#rev-cb26a6db3e2d) is unchanged.

## What a counterexample would require

[The combined proof](Lean/Passage14.lean) defines a region with seven cases, including the eight-dimensional box above. The theorem `local_result` gives $\nu\ge s$ throughout this region, with equality only for a solid similar to Hervay’s candidate. For each full-dimensional member, `disk_solution` gives a solution to the [four-parameter test](Lean/Passage13.lean). It consists of two points in closed disks describing the projection planes, one sign and four independent tight constraints.

For any search plan and trace, `counterexample_iff` gives an equivalent condition for failure of the conjectured comparison. A surviving box must contain a screened grid point with a nearby normalized global minimizer that meets the earlier exclusions, lies outside this region even up to similarity and has no solution to the four-parameter test. It remains to rule out such a minimizer.

## Earlier proofs and the grid correction

The following sections summarize [version 13](Lean/Passage13.lean). The factor of 10,000 refers to the change in the uniform excess between versions 12 and 13. The new geometric results do not change the counts in that version’s replacement search.

### Correction to the earlier grid reports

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

## Version 13 replacement search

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

Download the [proof bundle](https://devsingh05.github.io/math/five-vertex-nieuwland/v14/Proof.zip) and follow the instructions in `Lean/README.md`. The [entry point](Lean/Passage14.lean) brings together 1038 project modules. See the [verification record](Verification.txt), [axiom audit](Audit/Lean.txt) and [kernel replay](Audit/Replay.txt). The proof of the uniform bound is independent of the numerical searches. The numerical checks on the targeted populations are separate from the Lean proofs. The [version 13 archive](https://devsingh05.github.io/math/five-vertex-nieuwland/v13/Proof.zip) contains the earlier grid guide. The two withdrawn decision streams are used only to reproduce the correction. No journal peer review is recorded.

The proof uses Bence Hervay’s definitions and exact contact data, and the qualitative passage theorem of [Tom Murphy VII and the Noperts contributors](https://github.com/tom7/noperts/blob/df575cc1ba80616d9adc09bfce7f7c2aaedfc0c6/proof/Minimality/FewVertices.lean). The archive gives the full source credits and license texts. [Related work](Prior-work.md) · [Checksums](SHA256SUMS)
